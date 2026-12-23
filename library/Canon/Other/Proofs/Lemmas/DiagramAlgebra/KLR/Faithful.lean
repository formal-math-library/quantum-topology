import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.CrossingWords

/-!
# The polynomial representation is faithful

The cycle words of one strand are independent on each colour sequence over the algebra of the
crossings of the strands to its left, and hence `R(ν)` acts faithfully on polynomials over a
field.

## Main statements

* `Canon.KLR.mul_e_eq_zero_of_sum_cycleWord_eq_zero`: the decomposition by cycle words is unique.
* `Canon.KLR.polynomialRepresentation_injective`: the polynomial representation is faithful.
-/

noncomputable section

namespace Canon.KLR

universe u v

open MvPolynomial DividedDifference

variable {I : Type u} {D : CartanDatum I} {k : Type v} {ν : I →₀ ℕ}

/-- The letters of `τ_{n-1} τ_{n-2} ⋯ τ_{n-d}`. -/
def cycleLetters (n d : ℕ) : List ℕ := (List.range d).map fun j => n - 1 - j

lemma cycleLetters_succ (n d : ℕ) : cycleLetters n (d + 1) = cycleLetters n d ++ [n - 1 - d] := by
  simp [cycleLetters, List.range_succ]

lemma lt_of_mem_cycleLetters {n d a : ℕ} (hn : n < size ν) (ha : a ∈ cycleLetters n d) :
    a + 1 < size ν ∨ n = 0 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
  omega

section sublists

lemma wordPerm_cycleLetters (n : ℕ) : ∀ d ≤ n, wordPerm (cycleLetters n d) (n - d) = n
  | 0, _ => by simp [cycleLetters, wordPerm]
  | d + 1, hd => by
    rw [cycleLetters_succ, wordPerm_append, Equiv.Perm.mul_apply]
    simp only [wordPerm, mul_one]
    rw [show n - 1 - d + 1 = n - d by omega, show n - (d + 1) = n - 1 - d by omega,
      Equiv.swap_apply_left]
    exact wordPerm_cycleLetters n d (by omega)

/-- A proper subword of a cycle brings a later strand to position `n`. -/
lemma exists_wordPerm_eq_of_sublist (n : ℕ) : ∀ d ≤ n, ∀ u, u.Sublist (cycleLetters n d) →
    u ≠ cycleLetters n d → ∃ q, n - d < q ∧ q ≤ n ∧ wordPerm u q = n
  | 0, _, u, hu, hne => absurd (List.sublist_nil.1 (by simpa [cycleLetters] using hu))
      (by simpa [cycleLetters] using hne)
  | d + 1, hd, u, hu, hne => by
    rw [cycleLetters_succ] at hu hne
    obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := List.sublist_append_iff.1 hu
    rcases List.sublist_cons_iff.1 hu₂ with h | ⟨r, rfl, h⟩
    · obtain rfl := List.sublist_nil.1 h
      rw [List.append_nil] at hne ⊢
      rcases eq_or_ne u₁ (cycleLetters n d) with rfl | h₁
      · exact ⟨n - d, by omega, by omega, wordPerm_cycleLetters n d (by omega)⟩
      · obtain ⟨q, hq, hqn, e⟩ := exists_wordPerm_eq_of_sublist n d (by omega) u₁ hu₁ h₁
        exact ⟨q, by omega, hqn, e⟩
    · obtain rfl := List.sublist_nil.1 h
      obtain ⟨q, hq, hqn, e⟩ := exists_wordPerm_eq_of_sublist n d (by omega) u₁ hu₁
        fun e => hne (by rw [e])
      refine ⟨q, by omega, hqn, ?_⟩
      rw [wordPerm_append, Equiv.Perm.mul_apply]
      simp only [wordPerm, mul_one]
      rwa [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

end sublists

section ring

variable [CommRing k] (P : KLRParameters D k)

lemma crossingWord_cycleLetters (n d : ℕ) :
    crossingWord P ν (cycleLetters n d) = cycleWord P ν n d := by
  induction d with
  | zero => simp [crossingWord, cycleLetters, cycleWord]
  | succ d ih =>
    simp only [crossingWord, cycleLetters_succ, List.map_append, List.prod_append] at ih ⊢
    simp [ih, cycleWord]

variable (ν) in
/-- A substitution of variables that fixes those below `n` and moves the others to others. -/
def IsBlockMap (n : ℕ) (f : ℕ → ℕ) : Prop := (∀ q < n, f q = q) ∧ ∀ q, n ≤ q → n ≤ f q

/-- Renaming commutes with the action of a crossing that it does not move. -/
lemma rename_del_of_fix [IsDomain k] {a b : ℕ} (h : a ≠ b) (f : ℕ → ℕ) (ha : f a = a)
    (hb : f b = b) (h' : ∀ q, q ≠ a → q ≠ b → f q ≠ a ∧ f q ≠ b) (g : MvPolynomial ℕ k) :
    rename f (del a b g) = del a b (rename f g) ∧
      rename f (swapVars a b g) = swapVars a b (rename f g) := by
  have hcomm : f ∘ Equiv.swap a b = Equiv.swap a b ∘ f := by
    funext q
    simp only [Function.comp_apply]
    rcases eq_or_ne q a with rfl | hqa
    · rw [Equiv.swap_apply_left, ha, hb, Equiv.swap_apply_left]
    rcases eq_or_ne q b with rfl | hqb
    · rw [Equiv.swap_apply_right, ha, hb, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hqa hqb,
        Equiv.swap_apply_of_ne_of_ne (h' q hqa hqb).1 (h' q hqa hqb).2]
  have hs : rename f (swapVars a b g) = swapVars a b (rename f g) := by
    rw [swapVars, rename_rename, rename_rename, hcomm]
  refine ⟨mul_left_cancel₀ (sub_ne_zero.2 fun e => h (X_injective (R := k) e)) ?_, hs⟩
  have e₁ := congrArg (rename f) (eq_swapVars_add a b g)
  have e₂ := eq_swapVars_add a b (rename f g)
  simp only [map_add, map_mul, map_sub, rename_X, ha, hb, hs] at e₁
  linear_combination e₂ - e₁

end ring

variable [Field k] (P : KLRParameters D k)

/-- Operators of crossings below position `n` commute with renamings of the later variables. -/
lemma rename_polynomialRepresentation {n : ℕ} (hn : n ≤ size ν) {f : ℕ → ℕ} (hf : IsBlockMap n f)
    (hfix : ∀ q < size ν, f q = q) {r : KLRAlgebra P ν} (hr : r ∈ strandAlgebra P ν n)
    (v : PolySpace k ν) :
    (fun t => rename f (polynomialRepresentation P ν r v t)) =
      polynomialRepresentation P ν r fun t => rename f (v t) := by
  induction hr using Algebra.adjoin_induction generalizing v with
  | mem g hg =>
    funext t
    rcases hg with (⟨a, rfl⟩ | ⟨s, rfl⟩) | ⟨a, ha, rfl⟩
    · rcases lt_or_ge a (size ν) with h | h
      · simp [polynomialRepresentation, x, polyGen, h, hfix a h]
      · simp [x_out P h]
    · classical
      rcases eq_or_ne t s with rfl | h <;> simp [polynomialRepresentation, e, polyGen, *]
    · simp only [polynomialRepresentation, tau, lift_mk]
      show rename f (tauEntry P a t.1 (v (t.swap a))) = tauEntry P a t.1 (rename f (v (t.swap a)))
      simp only [Set.mem_ofPred_eq] at ha
      obtain ⟨l₁, l₂, j, i, hs, hl⟩ := t.exists_split₂ (show a + 1 < size ν by omega)
      have he : tauEntry P a t.1 = tauLocal P a i j := by
        subst hl
        simp [tauEntry, hs]
      have h := rename_del_of_fix (k := k) (show a ≠ a + 1 by omega) f (hf.1 a (by omega))
        (hf.1 (a + 1) ha) (fun q hqa hqb => by
          rcases lt_or_ge q n with hq | hq
          · rw [hf.1 q hq]; exact ⟨hqa, hqb⟩
          · have := hf.2 q hq; omega) (v (t.swap a))
      rw [he]
      rcases eq_or_ne i j with rfl | hij
      · simpa [tauLocal] using h.1
      · simp [tauLocal, hij, h.2, rename_pairEval, hf.1 a (by omega), hf.1 (a + 1) ha]
  | algebraMap c => funext t; simp [Algebra.algebraMap_eq_smul_one]
  | add p q _ _ hp hq =>
    simp only [map_add, LinearMap.add_apply, ← hp v, ← hq v]
    funext t
    simp
  | mul p q _ _ hp hq =>
    simp only [map_mul, Module.End.mul_apply]
    rw [← hq v, ← hp]

/-- Operators of crossings below position `n` commute with the polynomials that are symmetric in
the first `n` variables. -/
lemma polynomialRepresentation_mul_symmetric {n : ℕ} (hn : n ≤ size ν) {H : MvPolynomial ℕ k}
    (hH : ∀ a, a + 1 < n → swapVars a (a + 1) H = H) {r : KLRAlgebra P ν}
    (hr : r ∈ strandAlgebra P ν n) (v : PolySpace k ν) :
    polynomialRepresentation P ν r (fun t => H * v t) =
      fun t => H * polynomialRepresentation P ν r v t := by
  induction hr using Algebra.adjoin_induction generalizing v with
  | mem g hg =>
    funext t
    rcases hg with (⟨a, rfl⟩ | ⟨s, rfl⟩) | ⟨a, ha, rfl⟩
    · rcases lt_or_ge a (size ν) with h | h
      · simp [polynomialRepresentation, x, polyGen, h]
        ring
      · simp [x_out P h]
    · classical
      rcases eq_or_ne t s with rfl | h <;> simp [polynomialRepresentation, e, polyGen, *]
    · simp only [polynomialRepresentation, tau, lift_mk]
      show tauEntry P a t.1 (H * v (t.swap a)) = H * tauEntry P a t.1 (v (t.swap a))
      simp only [Set.mem_ofPred_eq] at ha
      obtain ⟨l₁, l₂, j, i, hs, hl⟩ := t.exists_split₂ (show a + 1 < size ν by omega)
      have he : tauEntry P a t.1 = tauLocal P a i j := by
        subst hl
        simp [tauEntry, hs]
      have h2 : del a (a + 1) H = 0 := by
        refine (mul_eq_zero.1 (?_ : (X a - X (a + 1)) * del a (a + 1) H = 0)).resolve_left
          (sub_ne_zero.2 fun e => absurd (X_injective (R := k) e) (by omega))
        have := eq_swapVars_add a (a + 1) H
        rw [hH a ha] at this
        linear_combination -this
      rw [he]
      rcases eq_or_ne i j with rfl | hij
      · simp [tauLocal, del_mul, h2, hH a ha]
      · simp [tauLocal, hij, hH a ha]
        ring
  | algebraMap c => funext t; simp [Algebra.algebraMap_eq_smul_one]
  | add p q _ _ hp hq =>
    simp only [map_add, LinearMap.add_apply, hp v, hq v]
    funext t
    simp [mul_add]
  | mul p q _ _ hp hq => simp only [map_mul, Module.End.mul_apply, hq v, hp]

/-- A non-zero polynomial divides a non-zero one that is symmetric in the first `n` variables. -/
lemma exists_symmetric_multiple {K : MvPolynomial ℕ k} (hK : K ≠ 0) (n : ℕ) {f : ℕ → ℕ}
    (hf : ∀ q < n, f q = q) (hf' : ∀ q, n ≤ q → n ≤ f q) (hfK : rename f K = K) :
    ∃ M, M ≠ 0 ∧ K ∣ M ∧ rename f M = M ∧ ∀ a, a + 1 < n → swapVars a (a + 1) M = M := by
  classical
  let σ (π : Equiv.Perm (Fin n)) : Equiv.Perm ℕ := π.extendDomain Fin.equivSubtype
  have hσ (π : Equiv.Perm (Fin n)) : f ∘ σ π = σ π ∘ f := by
    funext q
    rcases lt_or_ge q n with h | h
    · have hlt : σ π q < n := by
        rw [show σ π q = _ from Equiv.Perm.extendDomain_apply_subtype π Fin.equivSubtype h]
        exact (Fin.equivSubtype (π _)).2
      simp [hf q h, hf _ hlt]
    · simp only [Function.comp_apply, σ]
      rw [Equiv.Perm.extendDomain_apply_not_subtype π Fin.equivSubtype h.not_gt,
        Equiv.Perm.extendDomain_apply_not_subtype π Fin.equivSubtype (hf' q h).not_gt]
  refine ⟨∏ π : Equiv.Perm (Fin n), rename (σ π) K, ?_, ?_, ?_, fun a ha => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun π _ h =>
      hK (rename_injective _ (σ π).injective (h.trans (map_zero _).symm))
  · refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ 1))
    simp [σ]
  · rw [map_prod]
    refine Finset.prod_congr rfl fun π _ => ?_
    rw [rename_rename, hσ, ← rename_rename, hfK]
  · let s : Equiv.Perm (Fin n) := Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩
    have hs : σ s = Equiv.swap a (a + 1) := by
      ext q
      rcases lt_or_ge q n with h | h
      · simp only [σ, s]
        rw [Equiv.Perm.extendDomain_apply_subtype _ Fin.equivSubtype h]
        simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.equivSubtype]
        split_ifs <;> simp_all
      · simp only [σ]
        rw [Equiv.Perm.extendDomain_apply_not_subtype _ Fin.equivSubtype h.not_gt,
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft s) _ _ fun π => ?_
    rw [swapVars, rename_rename, Equiv.coe_mulLeft]
    simp only [σ, ← Equiv.Perm.extendDomain_mul, Equiv.Perm.coe_mul]
    rw [← hs]

open scoped IsMulCommutative in
/-- The polynomials in the dots of the `|ν|` strands. -/
def dotPoly (ν : I →₀ ℕ) : MvPolynomial (Fin (size ν)) k →ₐ[k] KLRAlgebra P ν :=
  haveI : IsMulCommutative (Algebra.adjoin k (Set.range (x P ν))) :=
    Algebra.isMulCommutative_adjoin k (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact x_mul_x P a b)
  (Algebra.adjoin k (Set.range (x P ν))).val.comp
    (MvPolynomial.aeval fun q => (⟨x P ν q, Algebra.subset_adjoin ⟨q.1, rfl⟩⟩ :
      Algebra.adjoin k (Set.range (x P ν))))

@[simp] lemma dotPoly_X (q : Fin (size ν)) : dotPoly P ν (X q) = x P ν q := by
  simp [dotPoly]

lemma dotPoly_commute_e (p : MvPolynomial (Fin (size ν)) k) (s : Seq ν) :
    dotPoly P ν p * e P s = e P s * dotPoly P ν p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [show (C r : MvPolynomial (Fin (size ν)) k) = algebraMap k _ r from rfl, AlgHom.commutes,
      Algebra.commutes]
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | mul_X p q hp =>
    rw [map_mul, dotPoly_X, mul_assoc, x_mul_e, ← mul_assoc, hp, mul_assoc]

/-- An element of the dot algebra times `e s` is a polynomial in the dots times `e s`. -/
lemma exists_dotPoly_mul_e {r : KLRAlgebra P ν} (hr : r ∈ dotAlgebra P ν) (s : Seq ν) :
    ∃ p, r * e P s = dotPoly P ν p * e P s := by
  classical
  induction hr using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · rcases lt_or_ge a (size ν) with h | h
      · exact ⟨X ⟨a, h⟩, by rw [dotPoly_X]⟩
      · exact ⟨0, by simp [x_out P h]⟩
    · rw [e_mul_e]
      rcases eq_or_ne t s with rfl | h
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [h]⟩
  | algebraMap c => exact ⟨algebraMap k _ c, by rw [AlgHom.commutes]⟩
  | add p q _ _ hp hq =>
    obtain ⟨⟨p', hp⟩, ⟨q', hq⟩⟩ := And.intro hp hq
    exact ⟨p' + q', by rw [map_add, add_mul, add_mul, hp, hq]⟩
  | mul p q _ _ hp hq =>
    obtain ⟨⟨p', hp⟩, ⟨q', hq⟩⟩ := And.intro hp hq
    refine ⟨p' * q', ?_⟩
    rw [mul_assoc, hq, dotPoly_commute_e, ← mul_assoc, hp, mul_assoc, ← dotPoly_commute_e,
      map_mul, mul_assoc]

open scoped Classical in
/-- Polynomials in the dots act by multiplication. -/
lemma polynomialRepresentation_dotPoly (p : MvPolynomial (Fin (size ν)) k) (s : Seq ν)
    (f : MvPolynomial ℕ k) :
    polynomialRepresentation P ν (dotPoly P ν p) (Pi.single s f) =
      Pi.single s (rename Fin.val p * f) := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C r =>
    rw [show (C r : MvPolynomial (Fin (size ν)) k) = algebraMap k _ r from rfl, AlgHom.commutes,
      AlgHom.commutes, Module.algebraMap_end_apply, AlgHom.commutes, ← Algebra.smul_def,
      Pi.single_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_mul, Pi.single_add]
  | mul_X p q hp =>
    rw [map_mul, map_mul, Module.End.mul_apply, dotPoly_X, polynomialRepresentation_x P q.2, hp,
      map_mul, rename_X, mul_assoc]

/-- An element of the dot algebra that kills the polynomials at the colours `s` kills `e s`. -/
lemma mul_e_eq_zero_of_mem_dotAlgebra {r : KLRAlgebra P ν} (hr : r ∈ dotAlgebra P ν) (s : Seq ν)
    (h : polynomialRepresentation P ν (r * e P s) = 0) : r * e P s = 0 := by
  classical
  obtain ⟨p, hp⟩ := exists_dotPoly_mul_e P hr s
  have h' := congrFun (LinearMap.congr_fun h
    (Pi.single s (1 : MvPolynomial ℕ k) : PolySpace k ν)) s
  rw [hp, map_mul, Module.End.mul_apply, polynomialRepresentation_e, if_pos rfl,
    polynomialRepresentation_dotPoly, Pi.single_eq_same, mul_one, LinearMap.zero_apply,
    Pi.zero_apply, ← map_zero (rename (R := k) Fin.val)] at h'
  rw [hp, rename_injective _ Fin.val_injective h', map_zero, zero_mul]

/-- The crossings below position `n` act faithfully. -/
def StrandFaithful (n : ℕ) : Prop :=
  ∀ r ∈ strandAlgebra P ν n, polynomialRepresentation P ν r = 0 → r = 0

open scoped Classical in
/-- The decomposition by cycle words is unique, if the crossings below position `n` act
faithfully. -/
theorem mul_e_eq_zero_of_sum_cycleWord_eq_zero_of_faithful {n : ℕ} (hn : n < size ν)
    (hF : StrandFaithful P (ν := ν) n) (s : Seq ν) (a : ℕ → KLRAlgebra P ν)
    (ha : ∀ d, a d ∈ strandAlgebra P ν n)
    (h : ∀ f, polynomialRepresentation P ν
      (∑ d ∈ Finset.range (n + 1), a d * cycleWord P ν n d) (Pi.single s f) = 0) :
    ∀ d ≤ n, a d * e P (wordSeq (cycleLetters n d) s) = 0 := by
  suffices key : ∀ m d, d ≤ n → n - d = m → a d * e P (wordSeq (cycleLetters n d) s) = 0 from
    fun d hd => key _ d hd rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro d hd hm
  subst hm
  set t := wordSeq (cycleLetters n d) s
  refine hF _ (mul_mem (ha d) (dotAlgebra_le_strandAlgebra P n (e_mem_dotAlgebra P t))) ?_
  refine polyGen_ext fun t' g => ?_
  rw [map_mul, Module.End.mul_apply, polynomialRepresentation_e]
  rcases eq_or_ne t t' with rfl | ht
  swap
  · simp [ht]
  rw [if_pos rfl, LinearMap.zero_apply]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z ∉ g.vars ∪ Finset.range (size ν) :=
    Infinite.exists_notMem_finset _
  simp only [Finset.mem_union, Finset.mem_range, not_or, not_lt] at hZ
  let f₀ : ℕ → ℕ := fun q => if q = Z then n else q
  have hfix : ∀ q < size ν, f₀ q = q := fun q hq => if_neg (by omega)
  have hblock : IsBlockMap n f₀ := ⟨fun q hq => hfix q (by omega), fun q hq => by
    simp only [f₀]; split_ifs <;> omega⟩
  let ev : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k := rename f₀
  have hff : f₀ ∘ f₀ = f₀ := by
    funext q
    simp only [Function.comp_apply, f₀]
    split_ifs <;> omega
  have hee (p : MvPolynomial ℕ k) : ev (ev p) = ev p := by rw [rename_rename, hff]
  have hgen : IsGeneric (size ν) ev := fun p q hp hq hpq Q hQ => by
    rw [show ev (pairEval Q p q) = rename f₀ (pairEval Q p q) from rfl, rename_pairEval,
      hfix p hp, hfix q hq, pairEval_eq_rename]
    refine fun e => hQ (rename_injective _ ?_ (e.trans (map_zero _).symm))
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  let G : MvPolynomial ℕ k := ∏ q ∈ Finset.Ioc (n - d) n, (X q - X Z)
  have hG (u : List ℕ) (hu : ∀ b ∈ u, b + 1 < size ν) {q : ℕ} (hq : n - d < q) (hqn : q ≤ n)
      (e : wordPerm u q = n) (p : MvPolynomial ℕ k) : ev (rename (wordPerm u) (G * p)) = 0 := by
    have hZu : wordPerm u Z = Z := by
      clear e
      induction u with
      | nil => simp [wordPerm]
      | cons b u ihu =>
        have := hu b (List.mem_cons_self ..)
        rw [wordPerm, Equiv.Perm.mul_apply, ihu fun c hc => hu c (List.mem_cons_of_mem _ hc),
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    rw [map_mul, map_mul, map_prod, map_prod,
      Finset.prod_eq_zero (Finset.mem_Ioc.2 ⟨hq, hqn⟩), zero_mul]
    simp [ev, e, hZu, f₀, show n ≠ Z by omega]
  have hlet (d' : ℕ) (hd' : d' ≤ n) : ∀ b ∈ cycleLetters n d', b + 1 < size ν := fun b hb =>
    (lt_of_mem_cycleLetters hn hb).resolve_right fun h0 => by
      subst h0
      simp [Nat.le_zero.1 hd', cycleLetters] at hb
  obtain ⟨F, G', hFne, hG'ne, hkey⟩ :=
    exists_eval_wordAction_eq P (cycleLetters n d) s hgen (hlet d hd)
  have hsub (p : MvPolynomial ℕ k) : ∀ u, u.Sublist (cycleLetters n d) → u ≠ cycleLetters n d →
      ev (rename (wordPerm u) (G * p)) = 0 := fun u hu hne => by
    obtain ⟨q, hq, hqn, e⟩ := exists_wordPerm_eq_of_sublist n d hd u hu hne
    exact hG u (fun b hb => hlet d hd b (hu.subset hb)) hq hqn e p
  -- the top coefficient kills the image of the evaluated cycle
  have hzero (p : MvPolynomial ℕ k) : polynomialRepresentation P ν (a d)
      (Pi.single t (ev (wordAction P (cycleLetters n d) s (G * p)))) = 0 := by
    have h' := congrArg (fun v : PolySpace k ν => fun t => ev (v t)) (h (G * p))
    simp only [Pi.zero_apply, map_zero] at h'
    rw [map_sum, LinearMap.sum_apply] at h'
    have hev : ∀ d', (fun t => ev (polynomialRepresentation P ν (a d' * cycleWord P ν n d')
        (Pi.single s (G * p)) t)) = polynomialRepresentation P ν (a d')
        (Pi.single (wordSeq (cycleLetters n d') s)
          (ev (wordAction P (cycleLetters n d') s (G * p)))) := fun d' => by
      rw [map_mul, Module.End.mul_apply, ← crossingWord_cycleLetters,
        polynomialRepresentation_crossingWord]
      rw [rename_polynomialRepresentation P hn.le hblock hfix (ha d')]
      congr 1
      funext t
      exact Pi.apply_single (fun _ => ev) (fun _ => map_zero _) _ _ t
    have hsum : ∑ d' ∈ Finset.range (n + 1), (fun t => ev (polynomialRepresentation P ν
        (a d' * cycleWord P ν n d') (Pi.single s (G * p)) t)) = 0 := by
      refine Eq.trans ?_ h'
      funext t
      simp [Finset.sum_apply]
    rw [Finset.sum_congr rfl fun d' _ => hev d',
      Finset.sum_eq_single d] at hsum
    · exact hsum
    · intro d' hd' hne
      have hd'n : d' ≤ n := by simpa [Nat.lt_succ_iff] using hd'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [eval_wordAction_eq_zero P _ s _ hgen (hlet d' hd'n), Pi.single_zero, map_zero]
        intro u hu
        rcases eq_or_ne u (cycleLetters n d') with rfl | hu'
        · exact hG _ (hlet d' hd'n) (by omega) (by omega) (wordPerm_cycleLetters n d' hd'n) p
        · obtain ⟨q, hq, hqn, e⟩ := exists_wordPerm_eq_of_sublist n d' hd'n u hu hu'
          exact hG u (fun b hb => hlet d' hd'n b (hu.subset hb)) (by omega) hqn e p
      · have hz := ih (n - d') (by omega) d' hd'n rfl
        have hzz := LinearMap.congr_fun (congrArg (polynomialRepresentation P ν) hz)
          (Pi.single (wordSeq (cycleLetters n d') s)
            (ev (wordAction P (cycleLetters n d') s (G * p))))
        rwa [map_mul, Module.End.mul_apply, polynomialRepresentation_e, if_pos rfl, map_zero,
          LinearMap.zero_apply] at hzz
    · intro hmem
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hd)) hmem
  let π := wordPerm (cycleLetters n d)
  let K := ev G' * ev (rename π G)
  have hK : K ≠ 0 := mul_ne_zero hG'ne (by
    rw [map_prod, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun q hq => ?_
    rw [Finset.mem_Ioc] at hq
    have hZπ : π Z = Z := by
      suffices hu : ∀ u : List ℕ, (∀ b ∈ u, b + 1 < size ν) → wordPerm u Z = Z from
        hu _ (hlet d hd)
      intro u
      induction u with
      | nil => simp [wordPerm]
      | cons b u ihu =>
        intro hu
        have := hu b (List.mem_cons_self ..)
        rw [wordPerm, Equiv.Perm.mul_apply, ihu fun c hc => hu c (List.mem_cons_of_mem _ hc),
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    have hne : π q ≠ n := fun e => by
      have := π.injective (e.trans (wordPerm_cycleLetters n d hd).symm)
      omega
    have hπq : π q ≠ Z := fun e => by
      have := π.injective (e.trans hZπ.symm)
      omega
    simp only [ev, map_sub, rename_X, hZπ, ne_eq, sub_eq_zero]
    intro e
    simp [f₀, hπq, hne] at e)
  have hfK : rename f₀ K = K := by rw [map_mul]; exact congrArg₂ (· * ·) (hee _) (hee _)
  obtain ⟨M, hM, ⟨M', hM'⟩, hfM, hsym⟩ :=
    exists_symmetric_multiple hK n hblock.1 hblock.2 hfK
  have hg : rename f₀ g = g := by
    refine (hom_congr_vars (f₁ := (rename f₀ : MvPolynomial ℕ k →ₐ[k] _).toRingHom)
      (f₂ := RingHom.id _) ?_ ?_ rfl)
    · ext r; simp
    · intro q hq _
      simp [f₀, show q ≠ Z from fun e => hZ.1 (e ▸ hq)]
  let p := rename π.symm (F * (M' * g))
  have hF' : ev (wordAction P (cycleLetters n d) s (G * p)) = M * g := by
    have e := hkey (G * p) (hsub p)
    have hπp : rename π p = F * (M' * g) := by
      rw [rename_rename, Equiv.self_comp_symm, rename_id, AlgHom.id_apply]
    rw [map_mul (rename π), hπp, map_mul ev, map_mul ev F] at e
    have h2 : K * ev (M' * g) = M * g := by
      have e1 : ev (M * g) = M * g := by rw [map_mul]; exact congrArg₂ (· * ·) hfM hg
      rw [← e1, hM', show K * M' * g = K * (M' * g) from mul_assoc _ _ _, map_mul ev K,
        show ev K = K from hfK]
    refine mul_left_cancel₀ hFne ?_
    rw [← h2]
    linear_combination e
  have := hzero p
  rw [hF', show Pi.single t (M * g) = fun t' => M * (Pi.single t g : PolySpace k ν) t' from
    funext fun t' => by rcases eq_or_ne t' t with rfl | h <;> simp [*],
    polynomialRepresentation_mul_symmetric P hn.le hsym (ha d)] at this
  funext t'
  exact (mul_eq_zero.1 (congrFun this t')).resolve_left hM

lemma strandFaithful : ∀ n ≤ size ν, StrandFaithful P (ν := ν) n
  | 0, _ => fun r hr h => by
    rw [← mul_one r, ← sum_e P, Finset.mul_sum]
    refine Finset.sum_eq_zero fun s _ => mul_e_eq_zero_of_mem_dotAlgebra P ?_ s ?_
    · refine Algebra.adjoin_mono ?_ hr
      simp
    · rw [map_mul, h, zero_mul]
  | n + 1, hn => fun r hr h => by
    classical
    rw [← mul_one r, ← sum_e P, Finset.mul_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    obtain ⟨a, ha, hra⟩ : ∃ a : ℕ → KLRAlgebra P ν, (∀ d, a d ∈ strandAlgebra P ν n) ∧
        r = ∑ d ∈ Finset.range (n + 1), a d * cycleWord P ν n d := by
      refine cycleSpan_induction P (C := fun r => ∃ a : ℕ → KLRAlgebra P ν,
        (∀ d, a d ∈ strandAlgebra P ν n) ∧
          r = ∑ d ∈ Finset.range (n + 1), a d * cycleWord P ν n d)
        (strandAlgebra_succ_le P n hr) (fun b hb l hl => ?_) ?_
      · refine ⟨fun d => if d = l then b else 0, fun d => ?_, ?_⟩
        · dsimp only; split_ifs
          exacts [hb, zero_mem _]
        · simp [Nat.lt_succ_of_le hl]
      · rintro y z ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, fun d => add_mem (ha d) (hb d), by
          simp [Finset.sum_add_distrib, add_mul]⟩
    have hz := mul_e_eq_zero_of_sum_cycleWord_eq_zero_of_faithful P (by omega)
      (strandFaithful n (by omega)) s a ha fun f => by rw [← hra, h, LinearMap.zero_apply]
    rw [hra, Finset.sum_mul]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hd
    rw [mul_assoc, ← crossingWord_cycleLetters, crossingWord_mul_e, ← mul_assoc, hz d hd,
      zero_mul]

open scoped Classical in
/-- The decomposition by cycle words is unique. -/
theorem mul_e_eq_zero_of_sum_cycleWord_eq_zero {n : ℕ} (hn : n < size ν) (s : Seq ν)
    (a : ℕ → KLRAlgebra P ν) (ha : ∀ d, a d ∈ strandAlgebra P ν n)
    (h : (∑ d ∈ Finset.range (n + 1), a d * cycleWord P ν n d) * e P s = 0) :
    ∀ d ≤ n, a d * e P (wordSeq (cycleLetters n d) s) = 0 := by
  refine mul_e_eq_zero_of_sum_cycleWord_eq_zero_of_faithful P hn (strandFaithful P n hn.le) s a ha
    fun f => ?_
  have h' := LinearMap.congr_fun (congrArg (polynomialRepresentation P ν) h)
    (Pi.single s f : PolySpace k ν)
  rwa [map_mul, Module.End.mul_apply, polynomialRepresentation_e, if_pos rfl, map_zero,
    LinearMap.zero_apply] at h'

/-- The polynomial representation of a KLR algebra over a field is faithful. -/
theorem polynomialRepresentation_injective :
    Function.Injective (polynomialRepresentation P ν) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr =>
    strandFaithful P (size ν) le_rfl r ?_ hr
  rw [strandAlgebra_eq_top]
  exact Algebra.mem_top

end Canon.KLR

end
