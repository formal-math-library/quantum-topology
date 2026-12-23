/-
Positivity of the roots of reduced words in the Weyl group of a Cartan datum.
-/
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.ReducedWord
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.LinearCombination

/-!
# Positivity of the roots of reduced words

For a Cartan datum `C`, with its Weyl group acting on the root lattice `I →₀ ℤ`:

* `CartanDatum.latticeForm`: the invariant form on the root lattice, and its invariance
  `CartanDatum.latticeForm_wordProd`;
* `CartanDatum.wordProd_single_nonneg`: if `u` is reduced and `u s_i` is not shorter than `u`,
  then `u α_i` is a combination of simple roots with coefficients `≥ 0` (by the decomposition
  of `u` along the words in two letters, and a norm argument in rank two);
* `CartanDatum.wordProd_single_nonneg_or_nonpos`: every image of a simple root is positive or
  negative;
* `CartanDatum.IsReducedWord.wordRoot_nonneg`, `CartanDatum.IsReducedWord.wordRoot_ne_single`:
  the roots of a reduced word are positive, and `α_i` is not a root of `u` when `i :: u` is
  reduced;
* `CartanDatum.IsLongestWord.exists_wordRoot_eq_single`, `CartanDatum.IsLongestWord.finite`,
  `CartanDatum.IsLongestWord.isFiniteType`: every simple root is a root of a longest reduced
  word; a datum with a longest reduced word has a finite index set and is of finite type;
* `CartanDatum.IsFiniteType.exists_isLongestWord`, `CartanDatum.exists_isLongestWord_iff`:
  conversely a datum of finite type has a longest reduced word.
-/

namespace QuantumGroup
namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-! ### The invariant form on the root lattice -/

/-- The invariant form `(μ, ν)` on the root lattice, with `(α_i, ν) = d i * ⟨ν, α_i^∨⟩`; on a
finite index set it is `CartanDatum.form μ (CartanDatum.toWeight ν)`. -/
noncomputable def latticeForm : (I →₀ ℤ) →+ (I →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun i =>
    (AddMonoidHom.compHom.flip ((AddMonoidHom.mulLeft (C.d i : ℤ)).comp (C.simpleCoroot i))).comp
      AddMonoidHom.mul

/-- The form with a multiple of a simple root on the left. -/
theorem latticeForm_single_left (i : I) (m : ℤ) (ν : I →₀ ℤ) :
    C.latticeForm (Finsupp.single i m) ν = m * ((C.d i : ℤ) * C.simpleCoroot i ν) := by
  rw [latticeForm, Finsupp.liftAddHom_apply_single]
  rfl

/-- The form on multiples of simple roots: `(m α_i, n α_j) = m n d i a i j`. -/
theorem latticeForm_single_single (i j : I) (m n : ℤ) :
    C.latticeForm (Finsupp.single i m) (Finsupp.single j n) =
      m * n * ((C.d i : ℤ) * C.cartan i j) := by
  rw [latticeForm_single_left, simpleCoroot_single]
  ring

/-- The form is symmetric. -/
theorem latticeForm_comm (μ ν : I →₀ ℤ) : C.latticeForm μ ν = C.latticeForm ν μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, AddMonoidHom.add_apply, hf, hg, map_add]
  | single i m =>
    induction ν using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg, map_add, AddMonoidHom.add_apply]
    | single j n =>
      rw [latticeForm_single_single, latticeForm_single_single]
      linear_combination (m * n) * C.symm i j

/-- The form with a multiple of a simple root on the right. -/
theorem latticeForm_single_right (μ : I →₀ ℤ) (i : I) (m : ℤ) :
    C.latticeForm μ (Finsupp.single i m) = m * ((C.d i : ℤ) * C.simpleCoroot i μ) := by
  rw [latticeForm_comm, latticeForm_single_left]

/-- The form is invariant under the simple reflections. -/
theorem latticeForm_rootLatticeReflection (l : I) (μ ν : I →₀ ℤ) :
    C.latticeForm (C.rootLatticeReflection l μ) (C.rootLatticeReflection l ν) =
      C.latticeForm μ ν := by
  rw [rootLatticeReflection_apply, rootLatticeReflection_apply, map_sub, map_sub,
    AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, latticeForm_single_left,
    latticeForm_single_right, latticeForm_single_single, C.cartan_diag]
  ring

/-- The form is invariant under the Weyl group. -/
theorem latticeForm_wordProd (x : List I) (μ ν : I →₀ ℤ) :
    C.latticeForm (C.wordProd x μ) (C.wordProd x ν) = C.latticeForm μ ν := by
  induction x with
  | nil => rfl
  | cons l x ih =>
    rw [wordProd_cons, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      latticeForm_rootLatticeReflection, ih]


/-! ### Inverses and reduced representatives -/

/-- Appending a letter composes with its reflection on the right. -/
theorem wordProd_append_singleton (u : List I) (i : I) :
    C.wordProd (u ++ [i]) = (C.wordProd u).comp (C.rootLatticeReflection i) := by
  rw [wordProd_append, wordProd_cons, wordProd_nil, AddMonoidHom.comp_id]

/-- Two equal letters in the middle of a word cancel. -/
theorem wordProd_append_singleton_append_cons (a : List I) (l : I) (b : List I) :
    C.wordProd ((a ++ [l]) ++ l :: b) = C.wordProd (a ++ b) := by
  rw [List.append_assoc, List.singleton_append, wordProd_append, wordProd_cons_cons_self,
    ← wordProd_append]

/-- The word read backwards spells the inverse. -/
theorem wordProd_reverse_comp (x : List I) :
    (C.wordProd x.reverse).comp (C.wordProd x) = AddMonoidHom.id _ := by
  induction x with
  | nil => rfl
  | cons l x ih =>
    rw [List.reverse_cons, wordProd_append_singleton, wordProd_cons, AddMonoidHom.comp_assoc,
      ← AddMonoidHom.comp_assoc (C.wordProd x), rootLatticeReflection_comp_self,
      AddMonoidHom.id_comp, ih]

/-- The word read backwards spells the inverse, applied to an element. -/
theorem wordProd_reverse_apply (x : List I) (μ : I →₀ ℤ) :
    C.wordProd x.reverse (C.wordProd x μ) = μ :=
  DFunLike.congr_fun (C.wordProd_reverse_comp x) μ

/-- The word read backwards spells the inverse, on the other side. -/
theorem wordProd_apply_reverse (x : List I) (μ : I →₀ ℤ) :
    C.wordProd x (C.wordProd x.reverse μ) = μ := by
  have h := C.wordProd_reverse_apply x.reverse μ
  rwa [List.reverse_reverse] at h

/-- The product of a word is injective. -/
theorem wordProd_injective (x : List I) : Function.Injective (C.wordProd x) := fun a b h => by
  rw [← C.wordProd_reverse_apply x a, h, C.wordProd_reverse_apply]

/-- A reduced word read backwards is reduced. -/
theorem IsReducedWord.reverse {w : List I} (h : C.IsReducedWord w) :
    C.IsReducedWord w.reverse := by
  intro v hv
  have h1 : C.wordProd v.reverse = C.wordProd w := by
    refine AddMonoidHom.ext fun μ => C.wordProd_injective v ?_
    rw [C.wordProd_apply_reverse, hv, C.wordProd_reverse_apply]
  have h2 := h v.reverse h1
  simpa using h2

/-- Every word has the product of a reduced word that is not longer. -/
theorem exists_isReducedWord (x : List I) :
    ∃ x' : List I, C.IsReducedWord x' ∧ C.wordProd x' = C.wordProd x ∧ x'.length ≤ x.length := by
  classical
  have hex : ∃ n, ∃ v : List I, C.wordProd v = C.wordProd x ∧ v.length = n := ⟨_, x, rfl, rfl⟩
  obtain ⟨v, hv, hlen⟩ := Nat.find_spec hex
  refine ⟨v, fun v' hv' => ?_, hv, ?_⟩
  · rw [hlen]
    exact Nat.find_min' hex ⟨v', hv'.trans hv, rfl⟩
  · rw [hlen]
    exact Nat.find_min' hex ⟨x, rfl, rfl⟩

/-! ### Positive roots that a simple reflection makes negative -/

/-- The image of a simple root under a word, expanded on two simple roots. -/
theorem wordProd_single_add_single_apply (a : List I) (i j : I) (m n : ℤ) (k : I) :
    C.wordProd a (Finsupp.single i m + Finsupp.single j n) k =
      m * C.wordProd a (Finsupp.single i 1) k + n * C.wordProd a (Finsupp.single j 1) k := by
  rw [map_add, ← Finsupp.smul_single_one i m, ← Finsupp.smul_single_one j n, map_zsmul,
    map_zsmul]
  simp

/-- A positive root that the reflection `s_l` makes negative is the simple root `α_l`. -/
theorem wordProd_single_eq_single_of_nonneg_of_nonpos (x : List I) (i l : I)
    (h0 : 0 ≤ C.wordProd x (Finsupp.single i 1))
    (h1 : C.rootLatticeReflection l (C.wordProd x (Finsupp.single i 1)) ≤ 0) :
    C.wordProd x (Finsupp.single i 1) = Finsupp.single l 1 := by
  classical
  have hk : ∀ k, k ≠ l → C.wordProd x (Finsupp.single i 1) k = 0 := by
    intro k hk
    have h2 := Finsupp.le_def.mp h1 k
    rw [rootLatticeReflection_apply, Finsupp.sub_apply, Finsupp.single_apply, if_neg hk.symm,
      sub_zero, Finsupp.zero_apply] at h2
    exact le_antisymm h2 (Finsupp.le_def.mp h0 k)
  have hρ : C.wordProd x (Finsupp.single i 1) =
      Finsupp.single l (C.wordProd x (Finsupp.single i 1) l) := by
    ext k
    by_cases hkl : k = l
    · subst hkl
      simp
    · rw [hk k hkl, Finsupp.single_apply, if_neg (Ne.symm hkl)]
  have h3 : C.wordProd x.reverse (C.wordProd x (Finsupp.single i 1)) = Finsupp.single i 1 :=
    C.wordProd_reverse_apply x _
  rw [hρ, ← Finsupp.smul_single_one l, map_zsmul] at h3
  have h4 : C.wordProd x (Finsupp.single i 1) l *
      C.wordProd x.reverse (Finsupp.single l 1) i = 1 := by
    have h5 := DFunLike.congr_fun h3 i
    simpa using h5
  have h6 : C.wordProd x (Finsupp.single i 1) l = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h4 with h | h
    · exact h
    · have h7 := Finsupp.le_def.mp h0 l
      rw [h] at h7
      simp at h7
  rw [hρ, h6]

/-- If a word sends the simple root `α_i` to the simple root `α_l`, then it conjugates the
reflection `s_i` to the reflection `s_l`. -/
theorem wordProd_append_singleton_eq_cons (x : List I) (i l : I)
    (h : C.wordProd x (Finsupp.single i 1) = Finsupp.single l 1) :
    C.wordProd (x ++ [i]) = C.wordProd (l :: x) := by
  have hd : (C.d i : ℤ) = C.d l := by
    have h1 := C.latticeForm_wordProd x (Finsupp.single i 1) (Finsupp.single i 1)
    rw [h, latticeForm_single_single, latticeForm_single_single, C.cartan_diag,
      C.cartan_diag] at h1
    linarith
  have hdpos : (0 : ℤ) < C.d l := by exact_mod_cast C.d_pos l
  refine AddMonoidHom.ext fun μ => ?_
  rw [wordProd_append_singleton, wordProd_cons, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    rootLatticeReflection_apply, rootLatticeReflection_apply, map_sub]
  have h2 : C.wordProd x (Finsupp.single i (C.simpleCoroot i μ)) =
      Finsupp.single l (C.simpleCoroot i μ) := by
    rw [← Finsupp.smul_single_one i, map_zsmul, h, Finsupp.smul_single_one]
  have h3 : C.simpleCoroot i μ = C.simpleCoroot l (C.wordProd x μ) := by
    have h4 := C.latticeForm_wordProd x (Finsupp.single i 1) μ
    rw [h, latticeForm_single_left, latticeForm_single_left, one_mul, one_mul, hd] at h4
    exact (mul_left_cancel₀ hdpos.ne' h4).symm
  rw [h2, h3]


/-! ### Rank two -/

/-- In rank two the images of a simple root are positive or negative: a word in two letters
`i ≠ j` sends `α_i` to `m α_i + n α_j` with `m` and `n` of the same sign. -/
theorem exists_wordProd_single_eq_of_rankTwo {i j : I} (hij : i ≠ j) (b : List I)
    (hb : ∀ x ∈ b, x = i ∨ x = j) :
    ∃ m n : ℤ, C.wordProd b (Finsupp.single i 1) = Finsupp.single i m + Finsupp.single j n ∧
      ((0 ≤ m ∧ 0 ≤ n) ∨ (m ≤ 0 ∧ n ≤ 0)) := by
  have hspan : ∃ m n : ℤ,
      C.wordProd b (Finsupp.single i 1) = Finsupp.single i m + Finsupp.single j n := by
    induction b with
    | nil => exact ⟨1, 0, by simp⟩
    | cons l b ih =>
      obtain ⟨m, n, hmn⟩ := ih fun x hx => hb x (List.mem_cons_of_mem _ hx)
      rw [wordProd_cons, AddMonoidHom.comp_apply, hmn, rootLatticeReflection_apply]
      rcases hb l List.mem_cons_self with rfl | rfl
      · exact ⟨m - C.simpleCoroot l (Finsupp.single l m + Finsupp.single j n), n, by
          rw [Finsupp.single_sub]; abel⟩
      · exact ⟨m, n - C.simpleCoroot l (Finsupp.single i m + Finsupp.single l n), by
          rw [Finsupp.single_sub]; abel⟩
  obtain ⟨m, n, hmn⟩ := hspan
  refine ⟨m, n, hmn, ?_⟩
  have hnorm := C.latticeForm_wordProd b (Finsupp.single i 1) (Finsupp.single i 1)
  rw [hmn] at hnorm
  simp only [map_add, AddMonoidHom.add_apply, latticeForm_single_single, C.cartan_diag]
    at hnorm
  by_contra hcon
  have hcases : (0 < m ∧ n < 0) ∨ (m < 0 ∧ 0 < n) := by omega
  have hmn' : m * n < 0 := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_neg_of_pos_of_neg h1 h2
    · exact mul_neg_of_neg_of_pos h1 h2
  have hm2 : 1 ≤ m * m := by
    rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith
  have hn2 : 1 ≤ n * n := by
    rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> nlinarith
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hdj : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  have ha : (C.d i : ℤ) * C.cartan i j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdi.le (C.cartan_nonpos i j hij)
  have hs := C.symm i j
  have h1 : 0 ≤ (C.d i : ℤ) * C.cartan i j * (m * n) := mul_nonneg_of_nonpos_of_nonpos ha hmn'.le
  have h2 : (C.d i : ℤ) ≤ C.d i * (m * m) := le_mul_of_one_le_right hdi.le hm2
  have h3 : (C.d j : ℤ) ≤ C.d j * (n * n) := le_mul_of_one_le_right hdj.le hn2
  have h4 : n * m * ((C.d j : ℤ) * C.cartan j i) = (C.d i : ℤ) * C.cartan i j * (m * n) := by
    rw [← hs]
    ring
  rw [h4] at hnorm
  nlinarith

/-- Rank two: if a word `b` in two letters `i ≠ j` does not get shorter when `i` is appended,
then every final segment of `b` sends `α_i` to a combination of `α_i` and `α_j` with
coefficients `≥ 0`. -/
theorem exists_wordProd_single_nonneg_of_rankTwo {i j : I} (hij : i ≠ j) (b : List I)
    (hb : ∀ x ∈ b, x = i ∨ x = j)
    (h : ∀ v : List I, C.wordProd v = C.wordProd (b ++ [i]) → b.length ≤ v.length) :
    ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧
      C.wordProd b (Finsupp.single i 1) = Finsupp.single i m + Finsupp.single j n := by
  suffices H : ∀ c p : List I, b = p ++ c → ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧
      C.wordProd c (Finsupp.single i 1) = Finsupp.single i m + Finsupp.single j n from
    H b [] rfl
  intro c
  induction c with
  | nil => exact fun _ _ => ⟨1, 0, zero_le_one, le_rfl, by simp⟩
  | cons l c ih =>
    intro p hpc
    obtain ⟨m₀, n₀, hm₀, hn₀, hc⟩ := ih (p ++ [l]) (by rw [hpc]; simp)
    have hb' : ∀ x ∈ l :: c, x = i ∨ x = j := fun x hx =>
      hb x (by rw [hpc]; exact List.mem_append_right _ hx)
    obtain ⟨m, n, hmn, hsign⟩ := C.exists_wordProd_single_eq_of_rankTwo hij (l :: c) hb'
    rcases hsign with ⟨hm, hn⟩ | ⟨hm, hn⟩
    · exact ⟨m, n, hm, hn, hmn⟩
    · exfalso
      have hc0 : 0 ≤ C.wordProd c (Finsupp.single i 1) := by
        rw [hc]
        exact add_nonneg (Finsupp.single_nonneg.mpr hm₀) (Finsupp.single_nonneg.mpr hn₀)
      have hle : C.rootLatticeReflection l (C.wordProd c (Finsupp.single i 1)) ≤ 0 := by
        have h1 : C.wordProd (l :: c) (Finsupp.single i 1) ≤ 0 := by
          rw [hmn]
          exact add_nonpos (Finsupp.single_nonpos.mpr hm) (Finsupp.single_nonpos.mpr hn)
        exact h1
      have h2 := C.wordProd_single_eq_single_of_nonneg_of_nonpos c i l hc0 hle
      have h3 := C.wordProd_append_singleton_eq_cons c i l h2
      have h4 : C.wordProd (p ++ c) = C.wordProd (b ++ [i]) := by
        rw [hpc, List.append_assoc, List.cons_append, C.wordProd_append p (l :: (c ++ [i])),
          wordProd_cons, h3, ← wordProd_cons, wordProd_cons_cons_self, ← wordProd_append]
      have h5 := h (p ++ c) h4
      rw [hpc] at h5
      simp only [List.length_append, List.length_cons] at h5
      omega

/-! ### The fundamental lemma -/

/-- **Positivity.**  If `u` is a reduced word and no word spelling `u s_i` is shorter than `u`,
then `u` sends the simple root `α_i` to a combination of simple roots with coefficients
`≥ 0`. -/
theorem wordProd_single_nonneg {u : List I} (hu : C.IsReducedWord u) (i : I)
    (h : ∀ v : List I, C.wordProd v = C.wordProd (u ++ [i]) → u.length ≤ v.length) :
    0 ≤ C.wordProd u (Finsupp.single i 1) := by
  classical
  suffices H : ∀ (n : ℕ) (u : List I), u.length = n → C.IsReducedWord u → ∀ i : I,
      (∀ v : List I, C.wordProd v = C.wordProd (u ++ [i]) → u.length ≤ v.length) →
      0 ≤ C.wordProd u (Finsupp.single i 1) from H _ u rfl hu i h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro u hn hu i h
  rcases List.eq_nil_or_concat' u with rfl | ⟨u₀, j, rfl⟩
  · simp
  have hn' : u₀.length + 1 = n := by simpa using hn
  have hij : i ≠ j := by
    rintro rfl
    have h1 := h u₀ (by rw [wordProd_append_singleton_append_cons, List.append_nil])
    simp at h1
  have hex : ∃ m, ∃ a b : List I, (∀ x ∈ b, x = i ∨ x = j) ∧
      C.wordProd (a ++ b) = C.wordProd (u₀ ++ [j]) ∧ a.length + b.length = n ∧ a.length = m :=
    ⟨u₀.length, u₀, [j], by simp, rfl, by simpa using hn', rfl⟩
  obtain ⟨a, b, hb, hab, hlen, ham⟩ := Nat.find_spec hex
  have hred : C.IsReducedWord (a ++ b) := fun v hv => by
    have h1 := hu v (hv.trans hab)
    rw [hn] at h1
    rw [List.length_append, hlen]
    exact h1
  have ha : C.IsReducedWord a := IsReducedWord.of_append_left C hred
  have han : a.length < n := by
    have h1 : Nat.find hex ≤ u₀.length :=
      Nat.find_min' hex ⟨u₀, [j], by simp, rfl, by simpa using hn', rfl⟩
    omega
  have hNS : ∀ l : I, (l = i ∨ l = j) → ∀ v : List I,
      C.wordProd v = C.wordProd (a ++ [l]) → a.length ≤ v.length := by
    intro l hl v hv
    by_contra hlt
    have hprod : C.wordProd (v ++ l :: b) = C.wordProd (u₀ ++ [j]) := by
      rw [wordProd_append, hv, ← wordProd_append, wordProd_append_singleton_append_cons, hab]
    have h1 := hu (v ++ l :: b) hprod
    rw [hn] at h1
    simp only [List.length_append, List.length_cons] at h1
    have h2 : Nat.find hex ≤ v.length :=
      Nat.find_min' hex ⟨v, l :: b, by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl
        · exact hb x hx, hprod, by simp only [List.length_cons]; omega, rfl⟩
    omega
  have hai := IH a.length han a rfl ha i (hNS i (Or.inl rfl))
  have haj := IH a.length han a rfl ha j (hNS j (Or.inr rfl))
  have hNSb : ∀ v : List I, C.wordProd v = C.wordProd (b ++ [i]) → b.length ≤ v.length := by
    intro v hv
    have h1 := h (a ++ v) (by
      rw [wordProd_append, hv, ← wordProd_append, ← List.append_assoc, C.wordProd_append (a ++ b),
        hab, ← wordProd_append])
    rw [hn] at h1
    simp only [List.length_append] at h1
    omega
  obtain ⟨m, n', hm, hn0, hmn⟩ := C.exists_wordProd_single_nonneg_of_rankTwo hij b hb hNSb
  rw [← hab, wordProd_append, AddMonoidHom.comp_apply, hmn]
  refine Finsupp.le_def.mpr fun k => ?_
  rw [wordProd_single_add_single_apply, Finsupp.zero_apply]
  exact add_nonneg (mul_nonneg hm (Finsupp.le_def.mp hai k))
    (mul_nonneg hn0 (Finsupp.le_def.mp haj k))


/-- If `u` is reduced and some word spelling `u s_i` is not longer than `u`, then `u` sends the
simple root `α_i` to a combination of simple roots with coefficients `≤ 0`. -/
theorem wordProd_single_nonpos {u : List I} (hu : C.IsReducedWord u) (i : I) {v : List I}
    (hv : C.wordProd v = C.wordProd (u ++ [i])) (hlen : v.length ≤ u.length) :
    C.wordProd u (Finsupp.single i 1) ≤ 0 := by
  obtain ⟨v', hv'red, hv'prod, hv'len⟩ := C.exists_isReducedWord v
  have h1 : ∀ y : List I, C.wordProd y = C.wordProd (v' ++ [i]) → v'.length ≤ y.length := by
    intro y hy
    have h2 : C.wordProd y = C.wordProd u := by
      rw [hy, wordProd_append_singleton, hv'prod, hv, wordProd_append_singleton,
        AddMonoidHom.comp_assoc, rootLatticeReflection_comp_self, AddMonoidHom.comp_id]
    have h3 := hu y h2
    omega
  have h3 := C.wordProd_single_nonneg hv'red i h1
  rw [hv'prod, hv, wordProd_append_singleton, AddMonoidHom.comp_apply,
    rootLatticeReflection_single_self, Finsupp.single_neg, map_neg] at h3
  exact neg_nonneg.mp h3

/-- **Dichotomy.**  The image of a simple root under a word is a combination of simple roots
with all coefficients `≥ 0` or all coefficients `≤ 0`. -/
theorem wordProd_single_nonneg_or_nonpos (x : List I) (i : I) :
    0 ≤ C.wordProd x (Finsupp.single i 1) ∨ C.wordProd x (Finsupp.single i 1) ≤ 0 := by
  obtain ⟨x', hx', hprod, -⟩ := C.exists_isReducedWord x
  rw [← hprod]
  by_cases hNS : ∀ v : List I, C.wordProd v = C.wordProd (x' ++ [i]) → x'.length ≤ v.length
  · exact Or.inl (C.wordProd_single_nonneg hx' i hNS)
  · push Not at hNS
    obtain ⟨v, hv, hlt⟩ := hNS
    exact Or.inr (C.wordProd_single_nonpos hx' i hv hlt.le)

/-- A simple root is not sent to zero. -/
theorem wordProd_single_ne_zero (x : List I) (i : I) : C.wordProd x (Finsupp.single i 1) ≠ 0 := by
  intro h
  have h1 := C.wordProd_injective x (h.trans (map_zero _).symm)
  simp at h1

/-- If a reduced word `u` sends `α_i` to a combination of simple roots with coefficients `≥ 0`,
then `u` followed by `i` is reduced. -/
theorem IsReducedWord.append_singleton {u : List I} (hu : C.IsReducedWord u) (i : I)
    (h : 0 ≤ C.wordProd u (Finsupp.single i 1)) : C.IsReducedWord (u ++ [i]) := by
  intro v hv
  by_contra hlt
  have hlen : v.length ≤ u.length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hlt
    omega
  exact C.wordProd_single_ne_zero u i (le_antisymm (C.wordProd_single_nonpos hu i hv hlen) h)

/-! ### The roots of a reduced word -/

/-- Splitting a word at a position. -/
theorem eq_take_append_get_append_drop (w : List I) (r : Fin w.length) :
    w = (w.take r ++ [w.get r]) ++ w.drop (r + 1) := by
  simp

/-- The roots of a reduced word are combinations of simple roots with coefficients `≥ 0`. -/
theorem IsReducedWord.wordRoot_nonneg {w : List I} (hw : C.IsReducedWord w) (r : Fin w.length) :
    0 ≤ C.wordRoot w r := by
  have hred : C.IsReducedWord (w.take r ++ [w.get r]) :=
    IsReducedWord.of_append_left C (by rw [← eq_take_append_get_append_drop]; exact hw)
  refine C.wordProd_single_nonneg (IsReducedWord.of_append_left C hred) _ fun v hv => ?_
  have h1 := hred v hv
  simp only [List.length_append, List.length_cons, List.length_nil] at h1
  omega

/-- The roots of a word are not zero. -/
theorem wordRoot_ne_zero (w : List I) (r : Fin w.length) : C.wordRoot w r ≠ 0 :=
  C.wordProd_single_ne_zero _ _

/-- If `i :: u` is reduced, then `α_i` is not a root of the word `u`. -/
theorem IsReducedWord.wordRoot_ne_single {i : I} {u : List I} (h : C.IsReducedWord (i :: u))
    (r : Fin u.length) : C.wordRoot u r ≠ Finsupp.single i 1 := by
  intro hr
  have h3 := C.wordProd_append_singleton_eq_cons (u.take r) (u.get r) i hr
  have hprod : C.wordProd (u.take r ++ u.drop (r + 1)) = C.wordProd (i :: u) := by
    conv_rhs => rw [eq_take_append_get_append_drop u r]
    rw [wordProd_cons, C.wordProd_append (u.take r ++ [u.get r]), h3, ← AddMonoidHom.comp_assoc,
      ← wordProd_cons, wordProd_cons_cons_self, ← wordProd_append]
  have h4 := h _ hprod
  have h5 := r.2
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop] at h4
  omega

/-- A property that fails at `0` and holds at `t` starts to hold at some step before `t`. -/
theorem exists_lt_not_and_succ {P : ℕ → Prop} {t : ℕ} (h0 : ¬ P 0) (ht : P t) :
    ∃ k, k < t ∧ ¬ P k ∧ P (k + 1) := by
  induction t with
  | zero => exact absurd ht h0
  | succ t ih =>
    by_cases hPt : P t
    · obtain ⟨k, hk, h1, h2⟩ := ih hPt
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · exact ⟨t, Nat.lt_succ_self t, hPt, ht⟩

/-- A longest reduced word sends every simple root to a combination of simple roots with
coefficients `≤ 0`. -/
theorem IsLongestWord.wordProd_single_nonpos {w : List I} (hw : C.IsLongestWord w) (j : I) :
    C.wordProd w (Finsupp.single j 1) ≤ 0 := by
  rcases C.wordProd_single_nonneg_or_nonpos w j with h | h
  · exfalso
    have h1 := hw.2 _ (IsReducedWord.append_singleton C hw.1 j h)
    simp at h1
  · exact h

/-- A longest reduced word read backwards is a longest reduced word. -/
theorem IsLongestWord.reverse {w : List I} (hw : C.IsLongestWord w) :
    C.IsLongestWord w.reverse :=
  ⟨IsReducedWord.reverse C hw.1, fun w' hw' => by rw [List.length_reverse]; exact hw.2 w' hw'⟩

/-- Every simple root is a root of a longest reduced word. -/
theorem IsLongestWord.exists_wordRoot_eq_single {w : List I} (hw : C.IsLongestWord w) (j : I) :
    ∃ r : Fin w.length, C.wordRoot w r = Finsupp.single j 1 := by
  have h0 : ¬ C.wordProd (w.take 0).reverse (Finsupp.single j 1) ≤ 0 := by
    intro h
    have h1 := Finsupp.le_def.mp h j
    simp at h1
  have ht : C.wordProd (w.take w.length).reverse (Finsupp.single j 1) ≤ 0 := by
    rw [List.take_length]
    exact IsLongestWord.wordProd_single_nonpos C (IsLongestWord.reverse C hw) j
  obtain ⟨k, hk, hk1, hk2⟩ := exists_lt_not_and_succ
    (P := fun k => C.wordProd (w.take k).reverse (Finsupp.single j 1) ≤ 0) h0 ht
  have hpos := (C.wordProd_single_nonneg_or_nonpos (w.take k).reverse j).resolve_right hk1
  have htake : (w.take (k + 1)).reverse = w[k] :: (w.take k).reverse := by
    rw [← List.take_append_getElem hk, List.reverse_append]
    rfl
  have hneg : C.rootLatticeReflection w[k]
      (C.wordProd (w.take k).reverse (Finsupp.single j 1)) ≤ 0 := by
    have h1 : C.wordProd (w.take (k + 1)).reverse (Finsupp.single j 1) ≤ 0 := hk2
    rw [htake, wordProd_cons] at h1
    exact h1
  have h2 := C.wordProd_single_eq_single_of_nonneg_of_nonpos _ j w[k] hpos hneg
  refine ⟨⟨k, hk⟩, ?_⟩
  have h3 := C.wordProd_apply_reverse (w.take k) (Finsupp.single j 1)
  rw [h2] at h3
  exact h3

/-- A Cartan datum with a longest reduced word has a finite index set. -/
theorem IsLongestWord.finite {w : List I} (hw : C.IsLongestWord w) : Finite I := by
  choose r hr using IsLongestWord.exists_wordRoot_eq_single C hw
  refine Finite.of_injective r fun j j' h => ?_
  have h1 : Finsupp.single j (1 : ℤ) = Finsupp.single j' 1 := by rw [← hr j, h, hr j']
  exact Finsupp.single_left_injective one_ne_zero h1


/-! ### A longest reduced word forces finite type -/

/-- An element of the root lattice that pairs nonpositively with every simple coroot is moved
up by every word. -/
theorem le_wordProd_of_simpleCoroot_nonpos {b : I →₀ ℤ} (hb : ∀ i, C.simpleCoroot i b ≤ 0)
    (x : List I) : b ≤ C.wordProd x b := by
  obtain ⟨u, hu, hprod, -⟩ := C.exists_isReducedWord x
  rw [← hprod]
  clear hprod
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u i ih =>
    have hu' : C.IsReducedWord u := IsReducedWord.of_append_left C hu
    have hpos : 0 ≤ C.wordProd u (Finsupp.single i 1) :=
      C.wordProd_single_nonneg hu' i fun v hv => by
        have h1 := hu v hv
        simp only [List.length_append, List.length_cons, List.length_nil] at h1
        omega
    have h1 := ih hu'
    rw [wordProd_append_singleton, AddMonoidHom.comp_apply, rootLatticeReflection_apply, map_sub,
      ← Finsupp.smul_single_one i, map_zsmul]
    refine Finsupp.le_def.mpr fun k => ?_
    have h2 := Finsupp.le_def.mp h1 k
    have h3 : 0 ≤ C.wordProd u (Finsupp.single i 1) k := Finsupp.le_def.mp hpos k
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (neg_nonneg.mpr (hb i)) h3]

/-- A longest reduced word sends every combination of simple roots with coefficients `≥ 0` to
one with coefficients `≤ 0`. -/
theorem IsLongestWord.wordProd_nonpos {w : List I} (hw : C.IsLongestWord w) {b : I →₀ ℤ}
    (hb : 0 ≤ b) : C.wordProd w b ≤ 0 := by
  have h1 : C.wordProd w b = ∑ j ∈ b.support, b j • C.wordProd w (Finsupp.single j 1) := by
    conv_lhs => rw [← Finsupp.sum_single b]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finsupp.smul_single_one j (b j), map_zsmul]
  rw [h1]
  refine Finset.sum_nonpos fun j _ => Finsupp.le_def.mpr fun k => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (Finsupp.le_def.mp hb j)
    (Finsupp.le_def.mp (IsLongestWord.wordProd_single_nonpos C hw j) k)

section FiniteType

variable [Fintype I]

/-- The pairing with a simple coroot as a sum over the index set. -/
theorem simpleCoroot_eq_sum (i : I) (μ : I →₀ ℤ) :
    C.simpleCoroot i μ = ∑ j, μ j * C.cartan i j := by
  conv_lhs => rw [← Finsupp.univ_sum_single μ]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => C.simpleCoroot_single i j (μ j)

/-- On a finite index set the form on the root lattice is `CartanDatum.form`, with the second
argument read as a weight. -/
theorem latticeForm_eq_form (μ ν : I →₀ ℤ) : C.latticeForm μ ν = C.form μ (C.toWeight ν) := by
  conv_lhs => rw [← Finsupp.univ_sum_single μ]
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  unfold form
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [latticeForm_single_left, simpleCoroot_eq_sum, toWeight_apply]

/-- The square length as a double sum. -/
theorem rootNorm_eq_sum (β : I → ℤ) :
    C.rootNorm β = ∑ i, ∑ j, β i * β j * ((C.d i : ℤ) * C.cartan i j) := by
  unfold rootNorm form
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toWeight_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Passing to the absolute values of the coefficients does not increase the square length. -/
theorem rootNorm_abs_le (β : I → ℤ) : C.rootNorm (fun i => |β i|) ≤ C.rootNorm β := by
  rw [rootNorm_eq_sum, rootNorm_eq_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [abs_mul_abs_self]
  · have h1 : (C.d i : ℤ) * C.cartan i j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (C.cartan_nonpos i j hij)
    have h2 : β i * β j ≤ |β i| * |β j| := by
      rw [← abs_mul]
      exact le_abs_self _
    exact mul_le_mul_of_nonpos_right h2 h1

/-- If the form is not positive definite, some nonzero combination of simple roots with
coefficients `≥ 0` pairs nonpositively with every simple coroot. -/
theorem exists_nonneg_toWeight_nonpos (hC : ¬ C.IsFiniteType) :
    ∃ b : I → ℤ, 0 ≤ b ∧ b ≠ 0 ∧ ∀ i, C.toWeight b i ≤ 0 := by
  classical
  unfold IsFiniteType at hC
  push Not at hC
  obtain ⟨β, hβ0, hβ⟩ := hC
  have hex : ∃ n : ℕ, ∃ b : I → ℤ, 0 ≤ b ∧ b ≠ 0 ∧ C.rootNorm b ≤ 0 ∧ ∑ i, b i = n := by
    refine ⟨(∑ i, |β i|).toNat, fun i => |β i|, fun i => abs_nonneg _, ?_,
      (C.rootNorm_abs_le β).trans hβ, ?_⟩
    · intro h
      exact hβ0 (funext fun i => abs_eq_zero.mp (congrFun h i))
    · exact (Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).symm
  obtain ⟨b, hb0, hbne, hbnorm, hbsum⟩ := Nat.find_spec hex
  refine ⟨b, hb0, hbne, fun i => ?_⟩
  by_contra hpos
  have hpos' : 0 < C.toWeight b i := not_le.mp hpos
  have hbi : 0 < b i := by
    by_contra hle
    have hbi0 : b i = 0 := le_antisymm (not_lt.mp hle) (hb0 i)
    have h1 : C.toWeight b i ≤ 0 := by
      rw [toWeight_apply]
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        rw [hbi0, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hb0 j) (C.cartan_nonpos i j hij)
    exact hpos h1
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hb'0 : 0 ≤ b - Pi.single i 1 := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp only [Pi.zero_apply, Pi.sub_apply, Pi.single_eq_of_ne hk, sub_zero]
      exact hb0 k
  have hnorm' : C.rootNorm (b - Pi.single i 1) ≤ 0 := by
    rw [rootNorm_sub, rootNorm_single, C.form_toWeight_comm, form_single_left]
    nlinarith
  have hb'ne : b - Pi.single i 1 ≠ 0 := by
    intro h0
    rw [sub_eq_zero.mp h0, rootNorm_single] at hbnorm
    omega
  have hsum1 : 1 ≤ ∑ k, b k :=
    le_trans (by omega) (Finset.single_le_sum (fun k _ => hb0 k) (Finset.mem_univ i))
  have hsum' : ∑ k, (b k - (Pi.single i 1 : I → ℤ) k) = ((Nat.find hex - 1 : ℕ) : ℤ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
    omega
  have h5 := Nat.find_min' hex ⟨b - Pi.single i 1, hb'0, hb'ne, hnorm', hsum'⟩
  omega

/-- A Cartan datum with a longest reduced word is of finite type. -/
theorem IsLongestWord.isFiniteType {w : List I} (hw : C.IsLongestWord w) : C.IsFiniteType := by
  by_contra hC
  obtain ⟨b, hb0, hbne, hb⟩ := C.exists_nonneg_toWeight_nonpos hC
  have hμ0 : (0 : I →₀ ℤ) ≤ Finsupp.equivFunOnFinite.symm b :=
    Finsupp.le_def.mpr fun i => hb0 i
  have hμ : ∀ i, C.simpleCoroot i (Finsupp.equivFunOnFinite.symm b) ≤ 0 := fun i => by
    rw [simpleCoroot_eq_sum, ← toWeight_apply]
    exact hb i
  have h1 := C.le_wordProd_of_simpleCoroot_nonpos hμ w
  have h2 := IsLongestWord.wordProd_nonpos C hw hμ0
  have h3 : Finsupp.equivFunOnFinite.symm b = 0 := le_antisymm (h1.trans h2) hμ0
  exact hbne (funext fun i => DFunLike.congr_fun h3 i)

/-- The square length of an element of the root lattice is its form with itself. -/
theorem rootNorm_coe (μ : I →₀ ℤ) : C.rootNorm (μ : I → ℤ) = C.latticeForm μ μ :=
  (C.latticeForm_eq_form μ μ).symm

/-- In finite type only finitely many additive maps of the root lattice are products of
words: the Weyl group is finite. -/
theorem IsFiniteType.finite_range_wordProd (hC : C.IsFiniteType) :
    (Set.range C.wordProd).Finite := by
  classical
  have hfin := hC.finite_setOf_rootNorm_le_const (∑ i, 2 * (C.d i : ℤ))
  have hpi : {f : I → I → ℤ |
      ∀ i, f i ∈ {β : I → ℤ | C.rootNorm β ≤ ∑ i, 2 * (C.d i : ℤ)}}.Finite :=
    Set.Finite.pi' fun _ => hfin
  refine Set.Finite.of_injOn (f := fun g i => (g (Finsupp.single i 1) : I → ℤ)) ?_ ?_ hpi
  · rintro _ ⟨w, rfl⟩ i
    show C.rootNorm (C.wordProd w (Finsupp.single i 1) : I → ℤ) ≤ _
    rw [rootNorm_coe, latticeForm_wordProd, latticeForm_single_single, C.cartan_diag]
    have h1 : (2 : ℤ) * C.d i ≤ ∑ i, 2 * (C.d i : ℤ) :=
      Finset.single_le_sum (f := fun i => 2 * (C.d i : ℤ))
        (fun j _ => mul_nonneg zero_le_two (Int.natCast_nonneg _)) (Finset.mem_univ i)
    linarith
  · intro g _ g' _ h
    refine Finsupp.addHom_ext fun i n => ?_
    have h1 : g (Finsupp.single i 1) = g' (Finsupp.single i 1) :=
      DFunLike.coe_injective (congrFun h i)
    rw [← Finsupp.smul_single_one i n, map_zsmul, map_zsmul, h1]

/-- A Cartan datum of finite type has a longest reduced word. -/
theorem IsFiniteType.exists_isLongestWord (hC : C.IsFiniteType) :
    ∃ w : List I, C.IsLongestWord w := by
  classical
  let rep : ((I →₀ ℤ) →+ (I →₀ ℤ)) → ℕ := fun g =>
    if h : ∃ w : List I, C.IsReducedWord w ∧ C.wordProd w = g then (Classical.choose h).length
    else 0
  have hrep : ∀ w : List I, C.IsReducedWord w → w.length = rep (C.wordProd w) := by
    intro w hw
    have h : ∃ w' : List I, C.IsReducedWord w' ∧ C.wordProd w' = C.wordProd w := ⟨w, hw, rfl⟩
    have h1 : rep (C.wordProd w) = (Classical.choose h).length := dif_pos h
    obtain ⟨h2, h3⟩ := Classical.choose_spec h
    rw [h1]
    exact le_antisymm (hw _ h3) (h2 w h3.symm)
  have hL : {n : ℕ | ∃ w : List I, C.IsReducedWord w ∧ w.length = n}.Finite := by
    refine (hC.finite_range_wordProd.image rep).subset ?_
    rintro n ⟨w, hw, rfl⟩
    exact ⟨C.wordProd w, ⟨w, rfl⟩, (hrep w hw).symm⟩
  obtain ⟨n, ⟨w, hw, rfl⟩, hmax⟩ := Set.exists_max_image _ id hL ⟨0, [], C.isReducedWord_nil, rfl⟩
  exact ⟨w, hw, fun w' hw' => hmax w'.length ⟨w', hw', rfl⟩⟩

/-- A Cartan datum on a finite index set has a longest reduced word exactly when it is of
finite type. -/
theorem exists_isLongestWord_iff : (∃ w : List I, C.IsLongestWord w) ↔ C.IsFiniteType :=
  ⟨fun ⟨_, hw⟩ => IsLongestWord.isFiniteType C hw, fun hC => hC.exists_isLongestWord⟩

end FiniteType

end CartanDatum
end QuantumGroup
