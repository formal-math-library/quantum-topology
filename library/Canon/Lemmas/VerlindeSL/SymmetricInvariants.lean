/-
Symmetric tensors in the word comodules of `O_q(SL_n)`.
-/
import Canon.Lemmas.Hecke.SymmetrizerTrace
import Canon.Lemmas.VerlindeSL.Primitive

/-!
# Symmetric tensors in the word comodules of `O_q(SL_n)`

Let `W_m` be the comodule of words of length `m` in `n ≥ 2` letters over `O_q(SL_n)`, `q : ℂˣ`,
with the action of the Hecke algebra with parameter `t = q ^ 2`. A vector of `W_m` is a symmetric
tensor when every generator of the Hecke algebra multiplies it by `t`; the symmetric tensors form
a subcomodule, the quantum symmetric power of the vector comodule.

* `VerlindeSL.symmetricTensors`: the subspace of symmetric tensors. It is stable under the
  action of the linear functionals, the Hecke algebra
  acts on it through the character of `t` (`VerlindeSL.wordRep_apply_of_mem_symmetricTensors`),
  and the parts of a symmetric tensor at the last letters are symmetric tensors
  (`VerlindeSL.lastCoeff_mem_symmetricTensors`).
* `VerlindeSL.eq_zero_of_lastCoeff_eq_zero`: a symmetric tensor of content `m ε_a + ε_b`,
  `a < b`, is determined by its part at the last letter `b`.
* `VerlindeSL.eq_smul_bas_of_mem_primitive_symmetricTensors`: if `q ^ 2 ≠ 1` and the quantum
  integers `1 + t + ⋯ + t ^ j`, `j < m`, do not vanish, the primitive weight vectors among the
  symmetric tensors of `W_m` are the multiples of the word with all letters equal to the first
  letter.
* `VerlindeSL.exists_heckeEnd_comp_comp_eq_smul`: under the same hypotheses, if an element `e`
  of the Hecke algebra absorbs the generators on the left with the eigenvalue `t`, then
  `e f e` is a multiple of `e` for every endomorphism `f` of the comodule `W_m`: the
  endomorphisms of the quantum symmetric power are scalars.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup HeckeAlgebraB

open HeckeAlgebraB.TensorRep (wordContent bas app)

namespace VerlindeSL

section Symmetric

variable (q : ℂˣ) (n m : ℕ)

/-- The symmetric tensors among the words of length `m`: the vectors that every generator of the
Hecke algebra with parameter `q ^ 2` multiplies by `q ^ 2`. -/
noncomputable def symmetricTensors : Submodule ℂ ((Fin m → Fin n) →₀ ℂ) :=
  ⨅ i : Fin (m - 1),
    LinearMap.ker (OqSL.wordRep q n m (T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) -
      ((q : ℂ) ^ 2) • (1 : Module.End ℂ ((Fin m → Fin n) →₀ ℂ)))

variable {q n m}

/-- A vector is a symmetric tensor when every generator multiplies it by `q ^ 2`. -/
theorem mem_symmetricTensors_iff {v : (Fin m → Fin n) →₀ ℂ} :
    v ∈ symmetricTensors q n m ↔ ∀ i : Fin (m - 1),
      OqSL.wordRep q n m (T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) v = ((q : ℂ) ^ 2) • v := by
  simp only [symmetricTensors, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]

/-- The quadratic relation of the Hecke algebra at its root `q ^ 2`. -/
theorem sq_mul_sq_eq (q : ℂˣ) :
    (q : ℂ) ^ 2 * (q : ℂ) ^ 2 = ((q : ℂ) ^ 2 - 1) * (q : ℂ) ^ 2 + (q : ℂ) ^ 2 := by
  ring

/-- The Hecke algebra acts on a symmetric tensor through the character of `q ^ 2`. -/
theorem wordRep_apply_of_mem_symmetricTensors {v : (Fin m → Fin n) →₀ ℂ}
    (hv : v ∈ symmetricTensors q n m)
    (x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) :
    OqSL.wordRep q n m x v =
      character ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) (sq_mul_sq_eq q) m x • v := by
  induction x using Induced.induction_left with
  | h1 => rw [map_one, map_one, Module.End.one_apply, one_smul]
  | hadd x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_smul]
  | hsmul r x hx => rw [map_smul, map_smul, LinearMap.smul_apply, hx, smul_eq_mul, mul_smul]
  | hmul i x hx =>
    rw [map_mul, map_mul, Module.End.mul_apply, hx, map_smul,
      mem_symmetricTensors_iff.1 hv i, character_T, smul_smul, mul_comm]

/-- An element of the Hecke algebra that absorbs the generators on the left with the eigenvalue
`q ^ 2` maps every vector to a symmetric tensor. -/
theorem wordRep_mem_symmetricTensors {e : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m}
    (he : ∀ i, T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i * e = (q : ℂ) ^ 2 • e)
    (w : (Fin m → Fin n) →₀ ℂ) : OqSL.wordRep q n m e w ∈ symmetricTensors q n m := by
  rw [mem_symmetricTensors_iff]
  intro i
  rw [← Module.End.mul_apply, ← map_mul, he, map_smul, LinearMap.smul_apply]

end Symmetric

section Letters

variable {q : ℂˣ} {n m : ℕ}

/-- A generator of the Hecke algebra multiplies a word with all letters equal by `q ^ 2`. -/
theorem wordRep_T_bas_const (a : Fin n) (i : Fin (m - 1)) :
    OqSL.wordRep q n m (T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) (bas fun _ => a) =
      ((q : ℂ) ^ 2) • (bas fun _ => a : (Fin m → Fin n) →₀ ℂ) := by
  rw [TensorRep.rep_T, TensorRep.op_bas, TensorRep.alpha_self, TensorRep.beta_self, zero_smul,
    add_zero]

/-- A word with all letters equal is a symmetric tensor. -/
theorem bas_const_mem_symmetricTensors (a : Fin n) :
    (bas fun _ => a : (Fin m → Fin n) →₀ ℂ) ∈ symmetricTensors q n m :=
  mem_symmetricTensors_iff.2 fun i => wordRep_T_bas_const a i

/-- The content of the word of length `m` with all letters equal to `a` is `m ε_a`. -/
theorem wordContent_const (a : Fin n) : wordContent (fun _ : Fin m => a) = Pi.single a m := by
  funext b
  rw [wordContent, Pi.single_apply]
  by_cases h : b = a
  · subst h
    rw [if_pos rfl, Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ,
      Fintype.card_fin]
  · rw [if_neg h, Finset.filter_false_of_mem (fun _ _ => Ne.symm h), Finset.card_empty]

/-- The only word of content `m ε_a` is the word with all letters equal to `a`. -/
theorem eq_const_of_wordContent_eq {a : Fin n} {J : Fin m → Fin n}
    (h : wordContent J = Pi.single a m) : J = fun _ => a := by
  funext p
  by_contra hp
  have h1 := congrFun h (J p)
  rw [Pi.single_eq_of_ne hp, wordContent, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at h1
  exact h1 (Finset.mem_univ p) rfl

/-- A vector of content `m ε_a` is a multiple of the word with all letters equal to `a`. -/
theorem eq_smul_bas_of_mem_wordWeight_single {a : Fin n} {u : (Fin m → Fin n) →₀ ℂ}
    (hu : u ∈ wordWeight n m (Pi.single a m)) :
    u = u (fun _ => a) • (bas fun _ => a : (Fin m → Fin n) →₀ ℂ) := by
  ext J
  rw [Finsupp.smul_apply, bas, Finsupp.single_apply, smul_eq_mul]
  by_cases hJ : (fun _ => a) = J
  · subst hJ
    rw [if_pos rfl, mul_one]
  · rw [if_neg hJ, mul_zero]
    by_contra h0
    exact hJ (eq_const_of_wordContent_eq (mem_wordWeight_iff.1 hu J h0)).symm

/-- The parts at the last letters of a symmetric tensor are symmetric tensors. -/
theorem lastCoeff_mem_symmetricTensors {u : (Fin (m + 1) → Fin n) →₀ ℂ}
    (hu : u ∈ symmetricTensors q n (m + 1)) (b : Fin n) :
    lastCoeff n m b u ∈ symmetricTensors q n m := by
  rw [mem_symmetricTensors_iff] at hu ⊢
  intro i
  rw [← lastCoeff_wordRep_incl, incl_T, hu, map_smul]

/-- Exchanging the last two letters of a word. -/
theorem snoc_snoc_comp_swap (L : Fin m → Fin n) (a b : Fin n) (i : Fin (m + 2 - 1))
    (hi : i.val = m) :
    (Fin.snoc (Fin.snoc L b : Fin (m + 1) → Fin n) a : Fin (m + 2) → Fin n) ∘
        Equiv.swap (TensorRep.posL i) (TensorRep.posR i) =
      Fin.snoc (Fin.snoc L a : Fin (m + 1) → Fin n) b := by
  have hL : TensorRep.posL i = (Fin.last m).castSucc := Fin.ext hi
  have hR : TensorRep.posR i = Fin.last (m + 1) := Fin.ext (by simp [TensorRep.posR, hi])
  rw [hL, hR]
  funext p
  rw [Function.comp_apply]
  cases p using Fin.lastCases with
  | last => rw [Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
  | cast p =>
    cases p using Fin.lastCases with
    | last => rw [Equiv.swap_apply_left, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
    | cast p =>
      rw [Equiv.swap_apply_of_ne_of_ne, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc]
      · intro h
        exact (Fin.castSucc_lt_last p).ne (Fin.castSucc_injective _ h)
      · exact (Fin.castSucc_lt_last _).ne

/-- A symmetric tensor of content `m ε_a + ε_b`, `a < b`, vanishes when its part at the last
letter `b` vanishes: its coefficients at the words with the letter `b` at an earlier position
are multiples of those with `b` at the next position. -/
theorem eq_zero_of_lastCoeff_eq_zero {a b : Fin n} (hab : a < b) :
    ∀ (m : ℕ) {u : (Fin (m + 1) → Fin n) →₀ ℂ}, u ∈ symmetricTensors q n (m + 1) →
      u ∈ wordWeight n (m + 1) (Pi.single a m + Pi.single b 1) → lastCoeff n m b u = 0 → u = 0
  | 0, u, _, hw, h0 => by
    refine eq_of_forall_lastCoeff_eq fun d => ?_
    rw [map_zero]
    by_cases hd : d = b
    · rw [hd, h0]
    · exact lastCoeff_eq_zero_of_mem_wordWeight hw d (by simp [hd])
  | m + 1, u, hu, hw, h0 => by
    have hκ : (Pi.single a m + Pi.single b 1 : Fin n → ℕ) + Pi.single a 1 =
        Pi.single a (m + 1) + Pi.single b 1 := by
      funext d
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
    have h1 : lastCoeff n (m + 1) a u = 0 := by
      refine eq_zero_of_lastCoeff_eq_zero hab m (lastCoeff_mem_symmetricTensors hu a)
        (lastCoeff_mem_wordWeight hw a hκ) ?_
      ext L
      rw [lastCoeff_apply, lastCoeff_apply, Finsupp.zero_apply]
      have hi := mem_symmetricTensors_iff.1 hu ⟨m, by omega⟩
      have h2 := DFunLike.congr_fun hi (Fin.snoc (Fin.snoc L b : Fin (m + 1) → Fin n) a)
      have h3 : u (Fin.snoc (Fin.snoc L a : Fin (m + 1) → Fin n) b) = 0 := by
        have := DFunLike.congr_fun h0 (Fin.snoc L a)
        rwa [lastCoeff_apply, Finsupp.zero_apply] at this
      rw [TensorRep.rep_T, TensorRep.op_apply, snoc_snoc_comp_swap L a b _ rfl, h3, mul_zero,
        add_zero, Finsupp.smul_apply, smul_eq_mul] at h2
      have hL : TensorRep.posL (⟨m, by omega⟩ : Fin (m + 2 - 1)) = (Fin.last m).castSucc :=
        Fin.ext rfl
      have hR : TensorRep.posR (⟨m, by omega⟩ : Fin (m + 2 - 1)) = Fin.last (m + 1) :=
        Fin.ext rfl
      rw [hL, hR, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last,
        TensorRep.alpha_of_gt _ _ hab] at h2
      linear_combination -h2
    refine eq_of_forall_lastCoeff_eq fun d => ?_
    rw [map_zero]
    by_cases hda : d = a
    · rw [hda, h1]
    by_cases hdb : d = b
    · rw [hdb, h0]
    · exact lastCoeff_eq_zero_of_mem_wordWeight hw d (by simp [hda, hdb])

end Letters

section Primitive

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- Appending the letter `a` to the word with all letters equal to `a`. -/
theorem snoc_const (a : Fin n) (m : ℕ) :
    (Fin.snoc (fun _ : Fin m => a) a : Fin (m + 1) → Fin n) = fun _ => a := by
  funext p
  cases p using Fin.lastCases with
  | last => rw [Fin.snoc_last]
  | cast p => rw [Fin.snoc_castSucc]

/-- The raising operator `φ_ba`, `a < b`, sends the word `a ⋯ a b` to a multiple of the word
`a ⋯ a a`. -/
theorem act_rCoeff_bas_snoc_const {a b : Fin n} (hab : a < b) (m : ℕ) :
    FDComod.act (OqSL.rCoeff q hc b a) (OqSL.wordComodule q n (m + 1))
        (bas (Fin.snoc (fun _ : Fin m => a) b : Fin (m + 1) → Fin n)) =
      (c * ((q : ℂ) - (↑q⁻¹ : ℂ)) * c ^ m) •
        (bas fun _ => a : (Fin (m + 1) → Fin n) →₀ ℂ) := by
  have hw : (bas fun _ => a : (Fin m → Fin n) →₀ ℂ) ∈ wordWeight n m (Pi.single a m) := by
    rw [← wordContent_const]
    exact single_mem_wordWeight _ 1
  rw [← TensorRep.app_bas, act_rCoeff_app, if_neg hab.ne, if_pos hab,
    act_rCoeff_eq_zero_of_mem_wordWeight hc hab (Pi.single_eq_of_ne hab.ne' _) hw, map_zero,
    smul_zero, zero_add, act_rCoeff_diag_of_mem_wordWeight hc b hw, Pi.single_eq_of_ne hab.ne',
    pow_zero, mul_one, map_smul, TensorRep.app_bas, smul_smul, snoc_const]

/-- The raising operator `φ_ba`, `a < b`, on the image of the word `a ⋯ a b` under an element
of the Hecke algebra. -/
theorem act_rCoeff_wordRep_bas_snoc_const {a b : Fin n} (hab : a < b) (m : ℕ)
    (y : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1)) :
    FDComod.act (OqSL.rCoeff q hc b a) (OqSL.wordComodule q n (m + 1))
        (OqSL.wordRep q n (m + 1) y
          (bas (Fin.snoc (fun _ : Fin m => a) b : Fin (m + 1) → Fin n))) =
      (c * ((q : ℂ) - (↑q⁻¹ : ℂ)) * c ^ m *
          character ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) (sq_mul_sq_eq q) (m + 1) y) •
        (bas fun _ => a : (Fin (m + 1) → Fin n) →₀ ℂ) := by
  have h := LinearMap.congr_fun
    (FDComod.act_comm (OqSL.rCoeff q hc b a) (OqSL.heckeEnd q n (m + 1) y))
    (bas (Fin.snoc (fun _ : Fin m => a) b : Fin (m + 1) → Fin n))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, OqSL.toLinearMap_heckeEnd,
    act_rCoeff_bas_snoc_const hc hab, map_smul,
    wordRep_apply_of_mem_symmetricTensors (bas_const_mem_symmetricTensors a), smul_smul] at h
  exact h.symm

/-- The basis vector of a word is not zero. -/
theorem bas_ne_zero {m : ℕ} (J : Fin m → Fin n) : (bas J : (Fin m → Fin n) →₀ ℂ) ≠ 0 := by
  rw [bas, Ne, Finsupp.single_eq_zero]
  exact one_ne_zero

include hc in
/-- A primitive symmetric tensor of content `m ε_a + ε_b`, `a < b`, vanishes, when `q ^ 2 ≠ 1`
and some element of the Hecke algebra absorbs the generators on the left with the eigenvalue
`q ^ 2` and has a nonzero character: the symmetric tensors of this content form a line, spanned
by the image of the word `a ⋯ a b`, which the raising operator `φ_ba` does not kill. -/
theorem eq_zero_of_mem_primitive_of_mem_wordWeight (hq : (q : ℂ) ^ 2 ≠ 1) {a b : Fin n}
    (hab : a < b) (m : ℕ) {y : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1)}
    (hy : ∀ i, T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i * y = (q : ℂ) ^ 2 • y)
    (hχ : character ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) (sq_mul_sq_eq q) (m + 1) y ≠ 0)
    {u : (Fin (m + 1) → Fin n) →₀ ℂ} (hu : u ∈ symmetricTensors q n (m + 1))
    (hw : u ∈ wordWeight n (m + 1) (Pi.single a m + Pi.single b 1))
    (hp : u ∈ primitive hc (OqSL.wordComodule q n (m + 1))) : u = 0 := by
  set u₁ : (Fin (m + 1) → Fin n) →₀ ℂ := OqSL.wordRep q n (m + 1) y
    (bas (Fin.snoc (fun _ : Fin m => a) b : Fin (m + 1) → Fin n)) with hu₁def
  have hu₁ : u₁ ∈ symmetricTensors q n (m + 1) := wordRep_mem_symmetricTensors hy _
  have hw₁ : u₁ ∈ wordWeight n (m + 1) (Pi.single a m + Pi.single b 1) := by
    have h1 : (bas (Fin.snoc (fun _ : Fin m => a) b : Fin (m + 1) → Fin n) :
        (Fin (m + 1) → Fin n) →₀ ℂ) ∈ wordWeight n (m + 1) (Pi.single a m + Pi.single b 1) := by
      rw [← wordContent_const, ← wordContent_snoc]
      exact single_mem_wordWeight _ 1
    exact toLinearMap_mem_wordWeight (OqSL.heckeEnd q n (m + 1) y) h1
  have hc0 : c ≠ 0 := ne_zero_of_pow_mul_eq_one hc a
  have hq' : (q : ℂ) - (↑q⁻¹ : ℂ) ≠ 0 := by
    intro h1
    apply hq
    have h2 : (q : ℂ) = (↑q⁻¹ : ℂ) := sub_eq_zero.1 h1
    calc (q : ℂ) ^ 2 = (q : ℂ) * (↑q⁻¹ : ℂ) := by rw [sq, ← h2]
      _ = 1 := by simp
  have hE₁ : FDComod.act (OqSL.rCoeff q hc b a) (OqSL.wordComodule q n (m + 1)) u₁ ≠ 0 := by
    rw [hu₁def, act_rCoeff_wordRep_bas_snoc_const hc hab]
    exact smul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hq') (pow_ne_zero m hc0)) hχ)
      (bas_ne_zero _)
  -- the parts at the last letter `b` are multiples of the word `a ⋯ a`
  have hx := eq_smul_bas_of_mem_wordWeight_single (lastCoeff_mem_wordWeight hw b rfl)
  have hx₁ := eq_smul_bas_of_mem_wordWeight_single (lastCoeff_mem_wordWeight hw₁ b rfl)
  set x := lastCoeff n m b u fun _ => a
  set x₁ := lastCoeff n m b u₁ fun _ => a
  have hx₁0 : x₁ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hx₁
    rw [eq_zero_of_lastCoeff_eq_zero hab m hu₁ hw₁ hx₁, map_zero] at hE₁
    exact hE₁ rfl
  have hu' : u - (x / x₁) • u₁ = 0 := by
    refine eq_zero_of_lastCoeff_eq_zero hab m
      ((symmetricTensors q n (m + 1)).sub_mem hu ((symmetricTensors q n (m + 1)).smul_mem _ hu₁))
      ((wordWeight n (m + 1) _).sub_mem hw ((wordWeight n (m + 1) _).smul_mem _ hw₁)) ?_
    rw [map_sub, map_smul, hx, hx₁, smul_smul, div_mul_cancel₀ _ hx₁0, sub_self]
  have hu2 : u = (x / x₁) • u₁ := sub_eq_zero.1 hu'
  have hE := (mem_primitive_iff hc).1 hp b a hab
  rw [hu2, map_smul] at hE
  rw [hu2, (smul_eq_zero.1 hE).resolve_right hE₁, zero_smul]

include hc in
/-- **The primitive vectors of the quantum symmetric power.** Let `q ^ 2 ≠ 1` and let the
quantum integers `1 + t + ⋯ + t ^ j`, `j < m`, at `t = q ^ 2` be nonzero. Then a nonzero
primitive weight vector among the symmetric tensors of length `m` has content `m ε_a` for the
first letter `a`, and is a multiple of the word with all letters equal to `a`. -/
theorem eq_smul_bas_of_mem_primitive_symmetricTensors (hq : (q : ℂ) ^ 2 ≠ 1) {a b : Fin n}
    (ha : (a : ℕ) = 0) (hb : (b : ℕ) = 1) :
    ∀ m : ℕ, (∀ j, j < m → ∑ k ∈ Finset.range (j + 1), ((q : ℂ) ^ 2) ^ k ≠ 0) →
      ∀ (μ : Fin n → ℕ) (w : (Fin m → Fin n) →₀ ℂ), w ∈ symmetricTensors q n m →
        w ∈ wordWeight n m μ → w ∈ primitive hc (OqSL.wordComodule q n m) → w ≠ 0 →
        μ = Pi.single a m ∧ ∃ x : ℂ, w = x • (bas fun _ => a : (Fin m → Fin n) →₀ ℂ)
  | 0, _, μ, w, _, hw, _, hw0 => by
    obtain ⟨J, hJ⟩ := Finsupp.ne_iff.1 hw0
    rw [Finsupp.zero_apply] at hJ
    have hμ : μ = Pi.single a 0 := by
      rw [← mem_wordWeight_iff.1 hw J hJ, ← wordContent_const]
      exact congrArg _ (Subsingleton.elim _ _)
    refine ⟨hμ, _, eq_smul_bas_of_mem_wordWeight_single ?_⟩
    rwa [hμ] at hw
  | m + 1, hm, ν, u, hu, huν, hup, hu0 => by
    have ih := eq_smul_bas_of_mem_primitive_symmetricTensors hq ha hb m
      fun j hj => hm j (by omega)
    obtain ⟨β, hν, -, -, hβ'⟩ := exists_lastCoeff_eq_smul_of_primitive hc hq
      (symmetricTensors q n m) ih (fun d => lastCoeff_mem_symmetricTensors hu d) huν hup hu0
    rcases Nat.lt_or_ge (β : ℕ) 1 with h0 | h1
    · -- the letter added is the first one
      have hβ : β = a := Fin.ext (by omega)
      have hν' : ν = Pi.single a (m + 1) := by
        rw [hν, hβ]
        funext d
        simp only [Pi.add_apply, Pi.single_apply]
        split_ifs <;> rfl
      refine ⟨hν', _, eq_smul_bas_of_mem_wordWeight_single ?_⟩
      rwa [hν'] at huν
    rcases h1.eq_or_lt with h1 | h2
    · -- the letter added is the second one: excluded by the raising operator
      exfalso
      have hβ : β = b := Fin.ext (by omega)
      obtain ⟨y, hy, hχ⟩ := Induced.exists_forall_T_mul (sq_mul_sq_eq q) m
        fun j hj => hm j (by omega)
      rw [hν, hβ] at huν
      exact hu0 (eq_zero_of_mem_primitive_of_mem_wordWeight hc hq
        (show a < b from Fin.lt_def.2 (by omega)) m hy hχ hu huν hup)
    · -- a later letter: the part at the letter before it vanishes by its content
      exfalso
      have hlt : (β : ℕ) - 1 < n := by omega
      refine hβ' ⟨(β : ℕ) - 1, hlt⟩ (by simp only; omega) ?_
      refine lastCoeff_eq_zero_of_mem_wordWeight huν _ ?_
      rw [hν, Pi.add_apply, Pi.single_eq_of_ne, Pi.single_eq_of_ne, add_zero]
      · intro h
        have := congrArg Fin.val h
        simp only at this
        omega
      · intro h
        have := congrArg Fin.val h
        simp only at this
        omega

end Primitive

section Endomorphisms

variable {q : ℂˣ} {n m : ℕ}

/-- A linear map on words that preserves the weight spaces commutes with the projections onto
them. -/
theorem filter_wordContent_apply {A : ((Fin m → Fin n) →₀ ℂ) →ₗ[ℂ] ((Fin m → Fin n) →₀ ℂ)}
    (hA : ∀ (μ : Fin n → ℕ) (u : (Fin m → Fin n) →₀ ℂ), u ∈ wordWeight n m μ →
      A u ∈ wordWeight n m μ) (μ : Fin n → ℕ) (w : (Fin m → Fin n) →₀ ℂ) :
    Finsupp.filter (fun J => wordContent J = μ) (A w) =
      A (Finsupp.filter (fun J => wordContent J = μ) w) := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.filter_zero, map_zero]
  | add u v hu hv => rw [map_add, Finsupp.filter_add, Finsupp.filter_add, hu, hv, map_add]
  | single J x =>
    by_cases hJ : wordContent J = μ
    · rw [Finsupp.filter_single_of_pos (p := fun J => wordContent J = μ) hJ,
        Finsupp.filter_eq_self_iff]
      exact mem_wordWeight_iff.1 (hA μ _ (hJ ▸ single_mem_wordWeight J x))
    · rw [Finsupp.filter_single_of_neg (p := fun J => wordContent J = μ) hJ, map_zero,
        Finsupp.filter_eq_zero_iff]
      intro K hK
      by_contra h0
      exact hJ ((mem_wordWeight_iff.1 (hA _ _ (single_mem_wordWeight J x)) K h0).symm.trans hK)

/-- **The endomorphisms of the quantum symmetric power are scalars.** Let `n ≥ 2`, `q ^ 2 ≠ 1`,
and let the quantum integers `1 + t + ⋯ + t ^ j`, `j < m`, at `t = q ^ 2` be nonzero. If an
element `e` of the Hecke algebra on `m` strands absorbs the generators on the left with the
eigenvalue `t`, then for every endomorphism `f` of the comodule of words of length `m` the
composite `e f e` is a multiple of `e`. -/
theorem exists_heckeEnd_comp_comp_eq_smul (hn : 2 ≤ n) (hq : (q : ℂ) ^ 2 ≠ 1)
    (hm : ∀ j, j < m → ∑ k ∈ Finset.range (j + 1), ((q : ℂ) ^ 2) ^ k ≠ 0)
    {e : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m}
    (he : ∀ i, T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i * e = (q : ℂ) ^ 2 • e)
    (f : End (OqSL.wordComodule q n m)) :
    ∃ a : ℂ, OqSL.heckeEnd q n m e ≫ f ≫ OqSL.heckeEnd q n m e = a • OqSL.heckeEnd q n m e := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ n * (q : ℂ) = 1 := by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((q : ℂ)⁻¹) (by omega : 0 < n)
    exact ⟨c, by rw [hc, inv_mul_cancel₀ q.ne_zero]⟩
  have h0n : 0 < n := by omega
  have h1n : 1 < n := by omega
  set z : Fin n := ⟨0, h0n⟩ with hz
  set v₀ : (Fin m → Fin n) →₀ ℂ := bas fun _ => z with hv₀
  have hv₀w : v₀ ∈ wordWeight n m (Pi.single z m) := by
    rw [← wordContent_const]
    exact single_mem_wordWeight _ 1
  -- an endomorphism with symmetric values that kills the word `z ⋯ z` is zero
  have key : ∀ H : End (OqSL.wordComodule q n m),
      (∀ w, FDComod.Hom.toLinearMap H w ∈ symmetricTensors q n m) →
      FDComod.Hom.toLinearMap H v₀ = 0 → H = 0 := by
    intro H hH hH0
    by_contra hne
    have hN0 : LinearMap.range (FDComod.Hom.toLinearMap H) ≠ ⊥ := by
      intro h
      exact hne (FDComod.hom_ext (LinearMap.range_eq_bot.1 h))
    have hN : ∀ φ : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ, ∀ w ∈ LinearMap.range (FDComod.Hom.toLinearMap H),
        FDComod.act φ (OqSL.wordComodule q n m) w ∈
          LinearMap.range (FDComod.Hom.toLinearMap H) := by
      rintro φ _ ⟨w, rfl⟩
      exact ⟨FDComod.act φ (OqSL.wordComodule q n m) w,
        LinearMap.congr_fun (FDComod.act_comm φ H) w⟩
    obtain ⟨μ, u, ⟨w, rfl⟩, hu0, huμ, hup⟩ := exists_primitive_of_stable hc _ hN hN0
    obtain ⟨rfl, x, hx⟩ := eq_smul_bas_of_mem_primitive_symmetricTensors hc hq
      (a := z) (b := ⟨1, h1n⟩) rfl rfl m hm μ _ (hH w) huμ hup hu0
    have h1 := filter_wordContent_apply (A := FDComod.Hom.toLinearMap H)
      (fun μ u hu => toLinearMap_mem_wordWeight H hu) (Pi.single z m) w
    rw [(Finsupp.filter_eq_self_iff _ _).2 (mem_wordWeight_iff.1 huμ),
      eq_smul_bas_of_mem_wordWeight_single (a := z)
        (u := Finsupp.filter (fun J => wordContent J = Pi.single z m) w)
        (mem_wordWeight_iff.2 fun J hJ => by
          by_contra hne
          exact hJ (Finsupp.filter_apply_neg _ _ hne)),
      map_smul, ← hv₀, hH0, smul_zero] at h1
    exact hu0 h1
  set Y : End (OqSL.wordComodule q n m) := OqSL.heckeEnd q n m e with hYdef
  set g : End (OqSL.wordComodule q n m) := Y ≫ f ≫ Y with hgdef
  set χ := character ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) (sq_mul_sq_eq q) m e with hχ
  have hY : FDComod.Hom.toLinearMap Y v₀ = χ • v₀ :=
    wordRep_apply_of_mem_symmetricTensors (bas_const_mem_symmetricTensors _) e
  have hYsym : ∀ w, FDComod.Hom.toLinearMap Y w ∈ symmetricTensors q n m :=
    fun w => wordRep_mem_symmetricTensors he w
  have hgsym : ∀ w, FDComod.Hom.toLinearMap g w ∈ symmetricTensors q n m := by
    intro w
    rw [hgdef, FDComod.toLinearMap_comp, FDComod.toLinearMap_comp, LinearMap.comp_apply,
      LinearMap.comp_apply]
    exact hYsym _
  -- the value of `e f e` at the word `z ⋯ z` is a multiple of it
  have hg := eq_smul_bas_of_mem_wordWeight_single (a := z) (toLinearMap_mem_wordWeight g hv₀w)
  rw [← hv₀] at hg
  have hsym : ∀ (a : ℂ) (w : (Fin m → Fin n) →₀ ℂ),
      FDComod.Hom.toLinearMap (g - a • Y) w ∈ symmetricTensors q n m := by
    intro a w
    rw [FDComod.toLinearMap_sub, FDComod.toLinearMap_smul, LinearMap.sub_apply,
      LinearMap.smul_apply]
    exact (symmetricTensors q n m).sub_mem (hgsym w) ((symmetricTensors q n m).smul_mem _ (hYsym w))
  by_cases hχ0 : χ = 0
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    refine key g hgsym ?_
    rw [hgdef, FDComod.toLinearMap_comp, FDComod.toLinearMap_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, hY, hχ0, zero_smul, map_zero, map_zero]
  · refine ⟨FDComod.Hom.toLinearMap g v₀ (fun _ => z) / χ, sub_eq_zero.1 (key _ (hsym _) ?_)⟩
    rw [FDComod.toLinearMap_sub, FDComod.toLinearMap_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, hY, smul_smul, div_mul_cancel₀ _ hχ0]
    exact sub_eq_zero.2 hg

end Endomorphisms

end VerlindeSL
