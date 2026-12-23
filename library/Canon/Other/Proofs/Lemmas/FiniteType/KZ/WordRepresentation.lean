import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Coefficients
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.List

/-!
# The representation on functions of short words

Left multiplication by letters acts on the functions of the words shorter than `N` by nilpotent
operators, and the values at the indicator of the empty word read off the coefficients of words.
The coefficients of the associator at these operators are universal: they give the associator of
every pair of elements of a nilpotent space.
-/

noncomputable section

open Filter Topology

namespace Canon.FiniteType.KZ

open NilpotentODE

/-- The words shorter than `N`. -/
abbrev ShortWord (N : ℕ) : Type := {w : List (Fin 2) // w.length < N}

local instance (N : ℕ) : Fintype (ShortWord N) := (List.finite_length_lt (Fin 2) N).fintype

/-- The operators on functions of short words. -/
abbrev WordOperator (N : ℕ) : Type := (ShortWord N → ℂ) →L[ℂ] (ShortWord N → ℂ)

variable {N : ℕ}

/-- The operator of left multiplication by a letter. -/
def letterOperator (N : ℕ) (a : Fin 2) : WordOperator N :=
  ContinuousLinearMap.pi fun w =>
    if w.1.head? = some a then
      ContinuousLinearMap.proj ⟨w.1.tail, lt_of_le_of_lt (by simp) w.2⟩
    else 0

/-- The indicator of the empty word. -/
def emptyIndicator (N : ℕ) (w : ShortWord N) : ℂ := if w.1 = [] then 1 else 0

/-- The value at the word `u` of an operator applied to the indicator of the empty word. -/
def wordValue (N : ℕ) (u : List (Fin 2)) : WordOperator N →L[ℂ] ℂ :=
  if h : u.length < N then
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ShortWord N => ℂ) ⟨u, h⟩).comp
      (ContinuousLinearMap.apply ℂ _ (emptyIndicator N))
  else 0

theorem wordValue_apply {u : List (Fin 2)} (h : u.length < N) (T : WordOperator N) :
    wordValue N u T = T (emptyIndicator N) ⟨u, h⟩ := by
  simp [wordValue, h]

theorem letterOperator_apply (a : Fin 2) (x : ShortWord N → ℂ) (w : ShortWord N) :
    letterOperator N a x w = if w.1.head? = some a then
      x ⟨w.1.tail, lt_of_le_of_lt (by simp) w.2⟩ else 0 := by
  simp only [letterOperator, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

theorem isWordCoeff_wordValue (N : ℕ) :
    IsWordCoeff (letterOperator N 0) (letterOperator N 1) N (wordValue N) := by
  have e : ∀ a, ![letterOperator N 0, letterOperator N 1] a = letterOperator N a :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  refine ⟨fun a u X h => ?_, fun a b u X h => ?_, fun a X => ?_, fun u h => ?_⟩
  · have hu : u.length < N := lt_of_le_of_lt (by simp) h
    simp [e, wordValue_apply h, wordValue_apply hu, letterOperator_apply]
  · rcases lt_or_ge (b :: u).length N with hl | hl
    · simp [e, wordValue_apply hl, letterOperator_apply, h]
    · rw [wordValue, dif_neg (Nat.not_lt.2 hl)]; rfl
  · rcases lt_or_ge ([] : List (Fin 2)).length N with hl | hl
    · simp [e, wordValue_apply hl, letterOperator_apply]
    · rw [wordValue, dif_neg (Nat.not_lt.2 hl)]; rfl
  · simp [wordValue_apply h, emptyIndicator]

private theorem isScalarTower_wordOperator :
    IsScalarTower ℂ (WordOperator N) (WordOperator N) :=
  ⟨fun c x y => by ext v; simp⟩

private theorem smulCommClass_wordOperator :
    SMulCommClass ℂ (WordOperator N) (WordOperator N) :=
  ⟨fun c x y => by ext v; simp⟩

attribute [local instance] isScalarTower_wordOperator smulCommClass_wordOperator

/-- The operators whose value at a word depends only on the words shorter by at least `k`. -/
def lengthRaising (N k : ℕ) : Submodule ℂ (WordOperator N) where
  carrier := {T | ∀ x w, (∀ v : ShortWord N, v.1.length + k ≤ w.1.length → x v = 0) → T x w = 0}
  add_mem' hS hT x w h := by simp [hS x w h, hT x w h]
  zero_mem' := by simp
  smul_mem' c T hT x w h := by simp [hT x w h]

theorem lengthRaising_antitone {j k : ℕ} (hjk : j ≤ k) : lengthRaising N k ≤ lengthRaising N j :=
  fun _ hT x w h => hT x w fun v hv => h v (by omega)

theorem lengthRaising_mul_le (j k : ℕ) :
    lengthRaising N j * lengthRaising N k ≤ lengthRaising N (j + k) :=
  Submodule.mul_le.2 fun _ hS T hT x w h =>
    hS (T x) w fun v hv => hT x v fun u hu => h u (by omega)

theorem lengthRaising_pow_le : ∀ k, lengthRaising N 1 ^ k ≤ lengthRaising N k
  | 0 => by
    rw [Submodule.pow_zero, Submodule.one_le]
    exact fun x w h => h w (by simp)
  | k + 1 => by
    rw [Submodule.pow_succ]
    exact le_trans (Submodule.mul_le.2 fun x hx y hy =>
      Submodule.mul_mem_mul (lengthRaising_pow_le k hx) hy) (lengthRaising_mul_le k 1)

theorem isNilpotentSpace_lengthRaising (N : ℕ) : IsNilpotentSpace (lengthRaising N 1) N where
  mul_le := (lengthRaising_mul_le 1 1).trans (lengthRaising_antitone one_le_two)
  pow_eq_bot := eq_bot_iff.2 fun T hT => (Submodule.mem_bot ℂ).2 <| by
    ext x w
    exact lengthRaising_pow_le N hT x w fun v hv => absurd w.2 (by omega)

theorem letterOperator_mem (N : ℕ) (a : Fin 2) : letterOperator N a ∈ lengthRaising N 1 := by
  intro x w h
  rw [letterOperator_apply]
  split_ifs with hw
  · obtain ⟨u, hu⟩ : ∃ u, w.1 = a :: u := ⟨_, (List.cons_head?_tail hw).symm⟩
    exact h _ (by simp [hu])
  · rfl

/-! ### Evaluation -/

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {A B : 𝔸} {I : Submodule ℂ 𝔸} {n : ℕ}

/-- Coefficient functionals of words are dual to the products of the elements. -/
theorem IsWordCoeff.apply_prod {φ : List (Fin 2) → 𝔸 →L[ℂ] ℂ} (hφ : IsWordCoeff A B N φ) :
    ∀ {u : List (Fin 2)} (v : List (Fin 2)), u.length < N →
      φ u (v.map ![A, B]).prod = if u = v then 1 else 0
  | u, [], h => by simpa using hφ.one u h
  | [], a :: v, _ => by simpa using hφ.nil a _
  | b :: u, a :: v, h => by
    rcases eq_or_ne b a with rfl | hb
    · simp [hφ.cons b u _ h, hφ.apply_prod v (lt_of_le_of_lt (by simp) h : u.length < N)]
    · simp [hφ.cons_ne a b u _ hb, hb]

theorem prod_map_mem_pow (hA : A ∈ I) (hB : B ∈ I) :
    ∀ w : List (Fin 2), (w.map ![A, B]).prod ∈ I ^ w.length
  | [] => by simp [Submodule.one_eq_span, Submodule.mem_span_singleton_self]
  | a :: w => by
    rw [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    refine Submodule.mul_mem_mul ?_ (prod_map_mem_pow hA hB w)
    fin_cases a <;> assumption

theorem prod_map_eq_zero (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I)
    {w : List (Fin 2)} (hw : n ≤ w.length) : (w.map ![A, B]).prod = 0 := by
  have := prod_map_mem_pow hA hB w
  rw [show w.length = n + (w.length - n) by omega, pow_add, h.pow_eq_bot, Submodule.bot_mul] at this
  exact (Submodule.mem_bot ℂ).1 this

/-- The sum of the products of `A` and `B` along short words, weighted by the values at them. -/
def evaluation (N : ℕ) (A B : 𝔸) : WordOperator N →L[ℂ] 𝔸 :=
  ∑ w : ShortWord N, (wordValue N w.1).smulRight (w.1.map ![A, B]).prod

theorem evaluation_apply (A B : 𝔸) (T : WordOperator N) :
    evaluation N A B T = ∑ w : ShortWord N, wordValue N w.1 T • (w.1.map ![A, B]).prod := by
  simp [evaluation]

theorem evaluation_one (A B : 𝔸) (hN : 0 < N) : evaluation N A B 1 = 1 := by
  rw [evaluation_apply, Fintype.sum_eq_single ⟨[], hN⟩ fun w hw => ?_]
  · simp [(isWordCoeff_wordValue N).one [] hN]
  · rw [(isWordCoeff_wordValue N).one _ w.2,
      if_neg fun h => hw (Subtype.ext h), zero_smul]

theorem evaluation_letterOperator_mul (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I)
    (hN : n < N) (a : Fin 2) (T : WordOperator N) :
    evaluation N A B (letterOperator N a * T) = ![A, B] a * evaluation N A B T := by
  simp only [evaluation_apply, Finset.mul_sum, mul_smul_comm]
  refine Finset.sum_bij_ne_zero (fun w _ _ => ⟨w.1.tail, lt_of_le_of_lt (by simp) w.2⟩)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro w _ hw w' _ hw' e
    have key : ∀ x : ShortWord N, wordValue N x.1 (letterOperator N a * T) •
        (x.1.map ![A, B]).prod ≠ 0 → x.1.head? = some a := fun x hx => by
      by_contra hc
      refine hx ?_
      rw [wordValue_apply x.2]
      simp [letterOperator_apply, hc]
    exact Subtype.ext ((List.cons_head?_tail (key w hw)).symm.trans
      ((congrArg (a :: ·) (congrArg Subtype.val e)).trans (List.cons_head?_tail (key w' hw'))))
  · intro v _ hv
    rcases lt_or_ge (a :: v.1).length N with hl | hl
    · refine ⟨⟨a :: v.1, hl⟩, Finset.mem_univ _, ?_, Subtype.ext rfl⟩
      simpa [wordValue_apply hl, wordValue_apply v.2, letterOperator_apply] using hv
    · exact absurd (by rw [prod_map_eq_zero h hA hB (by simp at hl; omega), mul_zero, smul_zero]) hv
  · intro w _ hw
    obtain ⟨_ | ⟨b, u⟩, hl⟩ := w
    · exact absurd (by simp [wordValue_apply hl, letterOperator_apply]) hw
    · rcases eq_or_ne b a with rfl | hb
      · simp [wordValue_apply hl, wordValue_apply (lt_of_le_of_lt (by simp) hl : u.length < N),
          letterOperator_apply]
      · exact absurd (by simp [wordValue_apply hl, letterOperator_apply, hb]) hw

/-! ### The universal coefficients -/

/-- The coefficient of a word in the associator. -/
def phiCoeff (w : List (Fin 2)) : ℂ :=
  wordValue (w.length + 1) w
    (phi (letterOperator (w.length + 1) 0) (letterOperator (w.length + 1) 1))

theorem phi_eq_evaluation [CompleteSpace 𝔸] (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I)
    (hN : n < N) :
    phi A B = evaluation N A B (phi (letterOperator N 0) (letterOperator N 1)) :=
  (map_phi (isNilpotentSpace_lengthRaising N) (letterOperator_mem N 0) (letterOperator_mem N 1)
    h hA hB (evaluation_one A B (by omega)) (evaluation_letterOperator_mul h hA hB hN 0)
    (evaluation_letterOperator_mul h hA hB hN 1)).symm

theorem wordValue_phi_eq {u : List (Fin 2)} {M : ℕ} (hu : u.length < M) (hMN : M < N) :
    wordValue N u (phi (letterOperator N 0) (letterOperator N 1)) =
      wordValue M u (phi (letterOperator M 0) (letterOperator M 1)) := by
  rw [phi_eq_evaluation (N := N) (isNilpotentSpace_lengthRaising M) (letterOperator_mem M 0)
    (letterOperator_mem M 1) hMN, evaluation_apply, map_sum]
  simp only [map_smul, (isWordCoeff_wordValue M).apply_prod _ hu]
  rw [Fintype.sum_eq_single ⟨u, hu.trans hMN⟩ fun w hw => by
    rw [if_neg fun e => hw (Subtype.ext e.symm), smul_zero]]
  simp

theorem wordValue_phi {u : List (Fin 2)} (hu : u.length < N) :
    wordValue N u (phi (letterOperator N 0) (letterOperator N 1)) = phiCoeff u := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hu) with h | h
  · subst h; rfl
  · exact wordValue_phi_eq (Nat.lt_succ_self _) h

theorem sum_shortWord {M : Type*} [AddCommMonoid M] (N : ℕ) (g : List (Fin 2) → M) :
    ∑ w : ShortWord N, g w.1 = ∑ k ∈ Finset.range N, ∑ f : Fin k → Fin 2, g (List.ofFn f) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun w _ => ⟨w.1.length, w.1.get⟩) (by simp) ?_ ?_ (by simp)
  · intro w _ w' _ e
    exact Subtype.ext ((List.ofFn_get w.1).symm.trans
      ((congrArg (fun p : Σ k, Fin k → Fin 2 => List.ofFn p.2) e).trans (List.ofFn_get w'.1)))
  · rintro ⟨k, f⟩ hk
    refine ⟨⟨List.ofFn f, by simpa using (Finset.mem_sigma.1 hk).1⟩, Finset.mem_univ _, ?_⟩
    exact List.equivSigmaTuple.apply_symm_apply ⟨k, f⟩

/-- The associator of two elements of a nilpotent space is the sum of their products along words,
weighted by the universal coefficients. -/
theorem phi_eq_sum_phiCoeff [CompleteSpace 𝔸] (h : IsNilpotentSpace I n) (hA : A ∈ I)
    (hB : B ∈ I) :
    phi A B = ∑ k ∈ Finset.range n, ∑ f : Fin k → Fin 2,
      phiCoeff (List.ofFn f) • (List.ofFn fun i => ![A, B] (f i)).prod := by
  rw [phi_eq_evaluation h hA hB n.lt_succ_self, evaluation_apply]
  simp only [fun w : ShortWord (n + 1) => wordValue_phi w.2]
  rw [sum_shortWord (n + 1) fun w => phiCoeff w • (w.map ![A, B]).prod, Finset.sum_range_succ,
    Finset.sum_eq_zero (s := Finset.univ) fun f _ => by
      rw [prod_map_eq_zero h hA hB (by simp), smul_zero]]
  simp [List.map_ofFn, Function.comp_def]

theorem phiCoeff_of_isConvergent {u : List (Fin 2)} (hu : IsConvergent u) :
    phiCoeff u = (-1 : ℂ) ^ u.count 1 * (multipleZeta (zetaArgs u) : ℂ) :=
  (isWordCoeff_wordValue _).apply_phi (isNilpotentSpace_lengthRaising _)
    (letterOperator_mem _ 0) (letterOperator_mem _ 1) hu (Nat.lt_succ_self _)

theorem phiCoeff_nil : phiCoeff [] = 1 := by
  rw [phiCoeff_of_isConvergent (by simp [IsConvergent]), List.count_nil, pow_zero, one_mul,
    show zetaArgs [] = [] from rfl, multipleZeta,
    tsum_eq_single ⟨fun i => i.elim0, fun i => i.elim0⟩
      fun k hk => absurd (Subtype.ext (funext fun i => i.elim0)) hk,
    show ∀ f : Fin ([] : List ℕ).length → ℝ, ∏ i, f i = 1 from fun f => Fin.prod_univ_zero f,
    Complex.ofReal_one]

theorem phi_zero_zero [CompleteSpace 𝔸] (h : IsNilpotentSpace I n) : phi (0 : 𝔸) 0 = 1 := by
  rw [phi_eq_evaluation (N := n + 1) h I.zero_mem I.zero_mem n.lt_succ_self, evaluation_apply,
    Fintype.sum_eq_single ⟨[], n.succ_pos⟩ fun w hw => ?_]
  · simp [wordValue_phi, phiCoeff_nil]
  · obtain ⟨_ | ⟨a, u⟩, hl⟩ := w
    · exact absurd (Subtype.ext rfl) hw
    · fin_cases a <;> simp

/-- The coefficients of the letters vanish. -/
theorem phiCoeff_singleton (a : Fin 2) : phiCoeff [a] = 0 := by
  set L := letterOperator 2 a with hL
  have hI := isNilpotentSpace_lengthRaising 2
  have key : phi (if a = 0 then L else 0) (if a = 1 then L else 0) = 1 := by
    rw [← phi_zero_zero hI]
    conv_lhs => rw [← zero_add (if a = 0 then L else 0), ← zero_add (if a = 1 then L else 0)]
    refine phi_add_central hI (zero_mem _) (zero_mem _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals fin_cases a <;> simp [hL, letterOperator_mem]
  have h1 := congrArg (wordValue 2 [a]) key
  rw [phi_eq_sum_phiCoeff hI (by fin_cases a <;> simp [hL, letterOperator_mem])
      (by fin_cases a <;> simp [hL, letterOperator_mem]),
    (isWordCoeff_wordValue 2).one _ (by simp)] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_sum,
    map_smul] at h1
  rw [Fintype.sum_unique, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two] at h1
  fin_cases a <;>
    simpa [hL, (isWordCoeff_wordValue 2).one, (isWordCoeff_wordValue 2).apply_prod,
      wordValue_apply, letterOperator_apply, emptyIndicator] using h1

end Canon.FiniteType.KZ
