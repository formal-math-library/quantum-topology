import Canon.NumberTheory.Diophantine.Effective

noncomputable section

open IsDedekindDomain NumberField MvPolynomial
open scoped RealInnerProductSpace

namespace Projectivization

/-- `ℙ⁰(ℚ)` has at most one point. -/
instance subsingleton_projectiveSpace_zero : Subsingleton (Projectivization ℚ (Fin 1 → ℚ)) := by
  refine ⟨fun P Q => ?_⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v hv, mk ℚ v hv = P := ⟨P.rep, P.rep_nonzero, P.mk_rep⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w hw, mk ℚ w hw = Q := ⟨Q.rep, Q.rep_nonzero, Q.mk_rep⟩
  have h0 : ∀ u : Fin 1 → ℚ, u ≠ 0 → u 0 ≠ 0 := fun u hu h =>
    hu (funext fun i => by fin_cases i; exact h)
  rw [mk_eq_mk_iff]
  refine ⟨Units.mk0 (v 0 / w 0) (div_ne_zero (h0 v hv) (h0 w hw)), funext fun i => ?_⟩
  fin_cases i
  simp [div_mul_cancel₀ _ (h0 w hw)]

/-- Every point of `ℙ⁰(ℚ)` has height `1`. -/
theorem mulHeight_projectiveSpace_zero (P : Projectivization ℚ (Fin 1 → ℚ)) : mulHeight P = 1 := by
  rw [← P.mk_rep, mulHeight_mk]
  exact Height.mulHeight_eq_one_of_subsingleton _

/-- `N_{ℙ⁰}(1) = 1`: the single point of `ℙ⁰(ℚ)` has height `1 ≤ 1`.
Catalogue: nt-not-counting-function-n-x-b. -/
theorem countingFunction_projectiveSpace_zero_one : countingFunction (n := 0) ∅ 1 = 1 := by
  rw [countingFunction, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (subsingleton_projectiveSpace_zero.elim a.1 b.1)⟩,
    ⟨⟨mk ℚ 1 one_ne_zero, fun f hf => absurd hf (Set.notMem_empty f), ?_⟩⟩⟩
  exact (mulHeight_projectiveSpace_zero _).le

/-- `N_{ℙ⁰}(1/2) = 0`: no point has height below `1`.
Catalogue: nt-not-counting-function-n-x-b. -/
theorem countingFunction_projectiveSpace_zero_half : countingFunction (n := 0) ∅ (1 / 2) = 0 := by
  rw [countingFunction, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨P, _, hP⟩ => ?_⟩
  rw [mulHeight_projectiveSpace_zero] at hP
  norm_num at hP

/-- The subscheme `x₀ = 0` of `ℙ⁰_ℚ` has no rational point: `N_X(1) = 0`.
Catalogue: nt-not-counting-function-n-x-b. -/
theorem countingFunction_X_zero_projectiveSpace_zero :
    countingFunction (n := 0) {X 0} 1 = 0 := by
  rw [countingFunction, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨P, hP, _⟩ => P.rep_nonzero ?_⟩
  have h := hP (X 0) rfl P.rep P.rep_nonzero P.mk_rep
  rw [eval_X] at h
  exact funext fun i => by fin_cases i; exact h

end Projectivization

namespace MvPolynomial

/-- `x` has the zero `0`: a YES instance of Hilbert's tenth problem over `ℚ`.
Catalogue: nt-def-hilbert-s-tenth-problem. -/
theorem X_mem_hilbertTenthProblem :
    (⟨1, X 0⟩ : Σ n : ℕ, MvPolynomial (Fin n) ℚ) ∈ hilbertTenthProblem ℚ :=
  ⟨fun _ => 0, by simp⟩

/-- `x² + 1` has no rational zero: a NO instance over `ℚ`.
Catalogue: nt-def-hilbert-s-tenth-problem. -/
theorem X_sq_add_one_notMem_hilbertTenthProblem_rat :
    (⟨1, X 0 ^ 2 + 1⟩ : Σ n : ℕ, MvPolynomial (Fin n) ℚ) ∉ hilbertTenthProblem ℚ := by
  rintro ⟨a, ha⟩
  simp only [map_add, map_pow, eval_X, map_one] at ha
  nlinarith [sq_nonneg (a 0)]

/-- `x² + 1` has the zero `i` over `ℂ`: the answer depends on the field.
Catalogue: nt-def-hilbert-s-tenth-problem. -/
theorem X_sq_add_one_mem_hilbertTenthProblem_complex :
    (⟨1, X 0 ^ 2 + 1⟩ : Σ n : ℕ, MvPolynomial (Fin n) ℂ) ∈ hilbertTenthProblem ℂ :=
  ⟨fun _ => Complex.I, by simp⟩

/-- The code `[([0, 2], a), ([1], b)]` in two variables decodes to `a x₁² + b x₀`.
Catalogue: nt-def-hilbert-s-tenth-problem. -/
theorem decodePoly_example {k : Type*} [Field k] (P : ComputableFieldPresentation k) (a b : ℕ) :
    P.decodePoly 2 [([0, 2], a), ([1], b)] = C (P.decode a) * X 1 ^ 2 + C (P.decode b) * X 0 := by
  simp [ComputableFieldPresentation.decodePoly, Fin.prod_univ_two]

/-- `𝔽₂` has a computable presentation, `n ↦ n mod 2` (the notion is not vacuous).
Catalogue: nt-def-hilbert-s-tenth-problem. -/
theorem nonempty_computableFieldPresentation_zmod_two :
    Nonempty (ComputableFieldPresentation (ZMod 2)) := by
  have h : PrimrecPred fun c : ℕ × ℕ => c.1 % 2 = c.2 % 2 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
      (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
  exact ⟨{
    decode := fun n => (n : ZMod 2)
    surjective := ZMod.natCast_zmod_surjective
    add := (· + ·)
    mul := (· * ·)
    computable_add := Primrec.nat_add.to_comp
    computable_mul := Primrec.nat_mul.to_comp
    decode_add := fun a b => Nat.cast_add a b
    decode_mul := fun a b => Nat.cast_mul a b
    computable_eq :=
      h.computablePred.of_eq fun c => (ZMod.natCast_eq_natCast_iff' c.1 c.2 2).symm }⟩

/-- The rational number `(p − q) / (r + 1)` coded by `n = ⟨p, ⟨q, r⟩⟩` (`Nat.pair`). -/
def ratDecode (n : ℕ) : ℚ :=
  ((n.unpair.1 : ℚ) - n.unpair.2.unpair.1) / (n.unpair.2.unpair.2 + 1)

/-- The code `⟨p, ⟨q, r⟩⟩` of `(p − q) / (r + 1)`. -/
def ratCode (p q r : ℕ) : ℕ := Nat.pair p (Nat.pair q r)

theorem ratDecode_ratCode (p q r : ℕ) :
    ratDecode (ratCode p q r) = ((p : ℚ) - q) / (r + 1) := by
  simp [ratDecode, ratCode]

/-- Addition on codes, `(p − q)/(r + 1) + (p' − q')/(r' + 1)` over `(r + 1)(r' + 1)`. -/
def ratAdd (a b : ℕ) : ℕ :=
  ratCode (a.unpair.1 * (b.unpair.2.unpair.2 + 1) + b.unpair.1 * (a.unpair.2.unpair.2 + 1))
    (a.unpair.2.unpair.1 * (b.unpair.2.unpair.2 + 1) +
      b.unpair.2.unpair.1 * (a.unpair.2.unpair.2 + 1))
    (a.unpair.2.unpair.2 * b.unpair.2.unpair.2 + a.unpair.2.unpair.2 + b.unpair.2.unpair.2)

/-- Multiplication on codes, `(pp' + qq') − (pq' + qp')` over `(r + 1)(r' + 1)`. -/
def ratMul (a b : ℕ) : ℕ :=
  ratCode (a.unpair.1 * b.unpair.1 + a.unpair.2.unpair.1 * b.unpair.2.unpair.1)
    (a.unpair.1 * b.unpair.2.unpair.1 + a.unpair.2.unpair.1 * b.unpair.1)
    (a.unpair.2.unpair.2 * b.unpair.2.unpair.2 + a.unpair.2.unpair.2 + b.unpair.2.unpair.2)

theorem primrec_unpair_fst : Primrec fun a : ℕ => a.unpair.1 :=
  Primrec.fst.comp Primrec.unpair

theorem primrec_unpair_snd_fst : Primrec fun a : ℕ => a.unpair.2.unpair.1 :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))

theorem primrec_unpair_snd_snd : Primrec fun a : ℕ => a.unpair.2.unpair.2 :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))

theorem primrec₂_ratAdd : Primrec₂ ratAdd := by
  have p := primrec_unpair_fst
  have q := primrec_unpair_snd_fst
  have r := primrec_unpair_snd_snd
  have ra := r.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have rb := r.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have da := Primrec.succ.comp ra
  have db := Primrec.succ.comp rb
  exact Primrec₂.natPair.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (p.comp Primrec.fst) db)
      (Primrec.nat_mul.comp (p.comp Primrec.snd) da))
    (Primrec₂.natPair.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (q.comp Primrec.fst) db)
        (Primrec.nat_mul.comp (q.comp Primrec.snd) da))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp ra rb) ra) rb))

theorem primrec₂_ratMul : Primrec₂ ratMul := by
  have p := primrec_unpair_fst
  have q := primrec_unpair_snd_fst
  have r := primrec_unpair_snd_snd
  have ra := r.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have rb := r.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have pa := p.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have pb := p.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have qa := q.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have qb := q.comp (Primrec.snd (α := ℕ) (β := ℕ))
  exact Primrec₂.natPair.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp pa pb) (Primrec.nat_mul.comp qa qb))
    (Primrec₂.natPair.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp pa qb) (Primrec.nat_mul.comp qa pb))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp ra rb) ra) rb))

theorem ratDecode_add (a b : ℕ) : ratDecode (ratAdd a b) = ratDecode a + ratDecode b := by
  rw [ratAdd, ratDecode_ratCode, ratDecode, ratDecode]
  push_cast
  field_simp
  ring

theorem ratDecode_mul (a b : ℕ) : ratDecode (ratMul a b) = ratDecode a * ratDecode b := by
  rw [ratMul, ratDecode_ratCode, ratDecode, ratDecode]
  push_cast
  field_simp
  ring

theorem ratDecode_eq_iff (a b : ℕ) : ratDecode a = ratDecode b ↔
    a.unpair.1 * (b.unpair.2.unpair.2 + 1) + b.unpair.2.unpair.1 * (a.unpair.2.unpair.2 + 1) =
      b.unpair.1 * (a.unpair.2.unpair.2 + 1) + a.unpair.2.unpair.1 * (b.unpair.2.unpair.2 + 1) := by
  rw [ratDecode, ratDecode, div_eq_div_iff (by positivity) (by positivity), ← Nat.cast_inj (R := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

theorem ratDecode_surjective : Function.Surjective ratDecode := by
  intro x
  refine ⟨ratCode x.num.toNat (-x.num).toNat (x.den - 1), ?_⟩
  have hn : ((x.num.toNat : ℚ) - ((-x.num).toNat : ℚ)) = x.num := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (Int.toNat_sub_toNat_neg x.num)
  have hd : (((x.den - 1 : ℕ) : ℚ) + 1) = x.den := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel x.den_pos]
  rw [ratDecode_ratCode, hn, hd, Rat.num_div_den]

/-- A computable presentation of `ℚ`, the prototypical global field: `⟨p, ⟨q, r⟩⟩` codes
`(p − q) / (r + 1)`; `+` and `·` act on codes by the school formulas, and two codes name the same
rational iff the cross-multiplied natural-number identity holds (primitive recursive).
Catalogue: nt-def-hilbert-s-tenth-problem. -/
def computableFieldPresentationRat : ComputableFieldPresentation ℚ where
  decode := ratDecode
  surjective := ratDecode_surjective
  add := ratAdd
  mul := ratMul
  computable_add := primrec₂_ratAdd.to_comp
  computable_mul := primrec₂_ratMul.to_comp
  decode_add := ratDecode_add
  decode_mul := ratDecode_mul
  computable_eq := by
    have p := primrec_unpair_fst
    have q := primrec_unpair_snd_fst
    have r := primrec_unpair_snd_snd
    have da := Primrec.succ.comp (r.comp (Primrec.fst (α := ℕ) (β := ℕ)))
    have db := Primrec.succ.comp (r.comp (Primrec.snd (α := ℕ) (β := ℕ)))
    have pa := p.comp (Primrec.fst (α := ℕ) (β := ℕ))
    have pb := p.comp (Primrec.snd (α := ℕ) (β := ℕ))
    have qa := q.comp (Primrec.fst (α := ℕ) (β := ℕ))
    have qb := q.comp (Primrec.snd (α := ℕ) (β := ℕ))
    have h : PrimrecPred fun c : ℕ × ℕ =>
        c.1.unpair.1 * (c.2.unpair.2.unpair.2 + 1) +
            c.2.unpair.2.unpair.1 * (c.1.unpair.2.unpair.2 + 1) =
          c.2.unpair.1 * (c.1.unpair.2.unpair.2 + 1) +
            c.1.unpair.2.unpair.1 * (c.2.unpair.2.unpair.2 + 1) :=
      Primrec.eq.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp pa db) (Primrec.nat_mul.comp qb da))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp pb da) (Primrec.nat_mul.comp qa db))
    exact h.computablePred.of_eq fun c => (ratDecode_eq_iff c.1 c.2).symm

/-- The computable presentation `n ↦ n mod 2` of `𝔽₂`.
Catalogue: nt-def-hilbert-s-tenth-problem. -/
def computableFieldPresentationZModTwo : ComputableFieldPresentation (ZMod 2) where
  decode n := (n : ZMod 2)
  surjective := ZMod.natCast_zmod_surjective
  add := (· + ·)
  mul := (· * ·)
  computable_add := Primrec.nat_add.to_comp
  computable_mul := Primrec.nat_mul.to_comp
  decode_add := fun a b => Nat.cast_add a b
  decode_mul := fun a b => Nat.cast_mul a b
  computable_eq :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
      (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))).computablePred.of_eq
      fun c => (ZMod.natCast_eq_natCast_iff' c.1 c.2 2).symm

/-- The point of `𝔽₂ⁿ` whose coordinates are the binary digits of `m`. -/
def zmodTwoPoint (n m : ℕ) : Fin n → ZMod 2 := fun i => ((m / 2 ^ (i : ℕ) % 2 : ℕ) : ZMod 2)

/-- The value, as a natural number, at `zmodTwoPoint n m` of the polynomial coded by
`c = (n, l)` under `computableFieldPresentationZModTwo`. -/
def zmodTwoEvalNat (c : ℕ × List (List ℕ × ℕ)) (m : ℕ) : ℕ :=
  (c.2.map fun t => t.2 * ((List.range c.1).map fun i => (m / 2 ^ i % 2) ^ t.1.getD i 0).prod).sum

theorem eval_zmodTwoPoint (c : ℕ × List (List ℕ × ℕ)) (m : ℕ) :
    eval (zmodTwoPoint c.1 m) (computableFieldPresentationZModTwo.decodePoly c.1 c.2) =
      (zmodTwoEvalNat c m : ZMod 2) := by
  simp only [ComputableFieldPresentation.decodePoly, zmodTwoEvalNat, map_list_sum, List.map_map,
    Nat.cast_list_sum]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, map_mul, eval_C, map_prod, map_pow, eval_X, Nat.cast_mul,
    Nat.cast_list_prod, List.map_map]
  congr 1
  simp only [zmodTwoPoint]
  rw [Fin.prod_univ_eq_prod_range (fun i => ((m / 2 ^ i % 2 : ℕ) : ZMod 2) ^ t.1.getD i 0),
    Finset.prod_eq_multiset_prod, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.prod_coe]
  simp [Function.comp_def]

theorem exists_zmodTwoPoint : ∀ (n : ℕ) (a : Fin n → ZMod 2), ∃ m < 2 ^ n, zmodTwoPoint n m = a
  | 0, a => ⟨0, by simp, funext fun i => i.elim0⟩
  | n + 1, a => by
    obtain ⟨m, hm, h⟩ := exists_zmodTwoPoint n (Fin.tail a)
    have h0 : (a 0).val < 2 := (a 0).val_lt
    refine ⟨(a 0).val + 2 * m, by rw [pow_succ]; omega, funext fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [zmodTwoPoint, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · have := congrFun h j
      simp only [zmodTwoPoint, Fin.tail] at this
      simp only [zmodTwoPoint, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [show ((a 0).val + 2 * m) / 2 = m by omega, this]

theorem mem_hilbertTenthProblem_zmodTwo_iff (c : ℕ × List (List ℕ × ℕ)) :
    (⟨c.1, computableFieldPresentationZModTwo.decodePoly c.1 c.2⟩ :
        Σ n : ℕ, MvPolynomial (Fin n) (ZMod 2)) ∈ hilbertTenthProblem (ZMod 2) ↔
      ∃ m < 2 ^ c.1, zmodTwoEvalNat c m % 2 = 0 := by
  simp only [hilbertTenthProblem, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨m, hm, rfl⟩ := exists_zmodTwoPoint c.1 a
    rw [eval_zmodTwoPoint, ZMod.natCast_eq_zero_iff] at ha
    exact ⟨m, hm, Nat.mod_eq_zero_of_dvd ha⟩
  · rintro ⟨m, -, hm⟩
    refine ⟨zmodTwoPoint c.1 m, ?_⟩
    rw [eval_zmodTwoPoint, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hm

theorem primrec_list_prod {α : Type*} [Primcodable α] {f : α → List ℕ} (hf : Primrec f) :
    Primrec fun a => (f a).prod :=
  (Primrec.list_foldr hf (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => List.prod_eq_foldr.symm

theorem primrec_list_sum {α : Type*} [Primcodable α] {f : α → List ℕ} (hf : Primrec f) :
    Primrec fun a => (f a).sum :=
  (Primrec.list_foldr hf (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => List.sum_eq_foldr.symm

theorem primrec₂_zmodTwoEvalNat : Primrec₂ zmodTwoEvalNat := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hfac : Primrec₂ fun (x : ((ℕ × List (List ℕ × ℕ)) × ℕ) × (List ℕ × ℕ)) (i : ℕ) =>
      (x.1.2 / 2 ^ i % 2) ^ x.2.1.getD i 0 :=
    hpow.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (hpow.comp (Primrec.const 2) Primrec.snd))
        (Primrec.const 2))
      ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hmono : Primrec₂ fun (y : (ℕ × List (List ℕ × ℕ)) × ℕ) (t : List ℕ × ℕ) =>
      t.2 * ((List.range y.1.1).map fun i => (y.2 / 2 ^ i % 2) ^ t.1.getD i 0).prod :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
      (primrec_list_prod (Primrec.list_map
        (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) hfac))
  exact primrec_list_sum (Primrec.list_map (Primrec.snd.comp Primrec.fst) hmono)

/-- Hilbert's tenth problem over `𝔽₂` is decidable (exhaustive search over the `2ⁿ` points of
`𝔽₂ⁿ`): a positive instance of `HilbertTenthDecidable`.
Catalogue: nt-def-hilbert-s-tenth-problem. -/
theorem hilbertTenthDecidable_zmodTwo :
    HilbertTenthDecidable computableFieldPresentationZModTwo := by
  have h : PrimrecPred fun c : ℕ × List (List ℕ × ℕ) =>
      ∃ m < 2 ^ c.1, zmodTwoEvalNat c m % 2 = 0 := by
    have hR : PrimrecRel fun (m : ℕ) (c : ℕ × List (List ℕ × ℕ)) =>
        zmodTwoEvalNat c m % 2 = 0 :=
      Primrec.eq.comp (Primrec.nat_mod.comp (primrec₂_zmodTwoEvalNat.comp Primrec.snd
        Primrec.fst) (Primrec.const 2)) (Primrec.const 0)
    have hp : Primrec fun c : ℕ × List (List ℕ × ℕ) => 2 ^ c.1 :=
      (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.fst
    exact ((PrimrecRel.exists_mem_list hR).comp (Primrec.list_range.comp hp) Primrec.id).of_eq
      fun c => by simp
  exact h.computablePred.of_eq fun c => (mem_hilbertTenthProblem_zmodTwo_iff c).symm

namespace ComputableFieldPresentation

variable {k : Type*} [Field k] (P : ComputableFieldPresentation k)

/-- The code `op (… op (op init (term 0)) (term 1) …) (term (len − 1))`. -/
def foldCode (op : ℕ → ℕ → ℕ) (init : ℕ) (term : ℕ → ℕ) : ℕ → ℕ
  | 0 => init
  | i + 1 => op (foldCode op init term i) (term i)

theorem computable_foldCode {α : Type*} [Primcodable α] {op : ℕ → ℕ → ℕ} (hop : Computable₂ op)
    {len init : α → ℕ} {term : α → ℕ → ℕ} (hlen : Computable len) (hinit : Computable init)
    (hterm : Computable₂ term) :
    Computable fun a => foldCode op (init a) (term a) (len a) := by
  refine (Computable.nat_rec hlen hinit (hop.comp (Computable.snd.comp Computable.snd)
    (hterm.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a => ?_
  induction len a with
  | zero => rfl
  | succ i ih => simp only [foldCode, ← ih]

theorem decode_foldCode_add (init : ℕ) (term : ℕ → ℕ) (len : ℕ) :
    P.decode (foldCode P.add init term len) =
      P.decode init + ∑ i ∈ Finset.range len, P.decode (term i) := by
  induction len with
  | zero => simp [foldCode]
  | succ i ih => rw [foldCode, P.decode_add, ih, Finset.sum_range_succ, add_assoc]

theorem decode_foldCode_mul (init : ℕ) (term : ℕ → ℕ) (len : ℕ) :
    P.decode (foldCode P.mul init term len) =
      P.decode init * ∏ i ∈ Finset.range len, P.decode (term i) := by
  induction len with
  | zero => simp [foldCode]
  | succ i ih => rw [foldCode, P.decode_mul, ih, Finset.prod_range_succ, mul_assoc]

/-- A code of `f(a)` for the polynomial `f` coded by `c = (n, l)` and the point `a` whose
`i`-th coordinate has code `x.getD i z` (`z`, `o` codes of `0`, `1`). -/
def evalCode (z o : ℕ) (c : ℕ × List (List ℕ × ℕ)) (x : List ℕ) : ℕ :=
  foldCode P.add z (fun j => foldCode P.mul (c.2.getD j ([], z)).2
    (fun i => foldCode P.mul o (fun _ => x.getD i z) ((c.2.getD j ([], z)).1.getD i 0)) c.1)
    c.2.length

theorem sum_range_getD {M β : Type*} [AddCommMonoid M] (g : β → M) (d : β) :
    ∀ l : List β, ∑ j ∈ Finset.range l.length, g (l.getD j d) = (l.map g).sum
  | [] => by simp
  | b :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, sum_range_getD g d l]

theorem decode_evalCode {z o : ℕ} (hz : P.decode z = 0) (ho : P.decode o = 1)
    (c : ℕ × List (List ℕ × ℕ)) (x : List ℕ) :
    P.decode (P.evalCode z o c x) =
      eval (fun i : Fin c.1 => P.decode (x.getD i z)) (P.decodePoly c.1 c.2) := by
  simp only [evalCode, decodePoly, decode_foldCode_add, decode_foldCode_mul, hz, ho, one_mul,
    Finset.prod_const, Finset.card_range, zero_add, map_list_sum, List.map_map]
  rw [sum_range_getD (fun t => P.decode t.2 * ∏ i ∈ Finset.range c.1,
    P.decode (x.getD i z) ^ t.1.getD i 0) ([], z) c.2]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp [map_prod]
  left
  exact (Fin.prod_univ_eq_prod_range (fun i => P.decode (x[i]?.getD z) ^ t.1[i]?.getD 0) c.1).symm

attribute [local irreducible] foldCode in
theorem computable_evalCode (z o : ℕ) :
    Computable₂ (P.evalCode z o) := by
  have hadd := P.computable_add
  have hmul := P.computable_mul
  have hgetD := (Primrec.list_getD (([], z) : List ℕ × ℕ)).to_comp
  have hgetN := (Primrec.list_getD (0 : ℕ)).to_comp
  have hgetZ := (Primrec.list_getD z).to_comp
  have ht : Computable fun b : ((ℕ × List (List ℕ × ℕ)) × List ℕ) × ℕ =>
      b.1.1.2.getD b.2 ([], z) :=
    hgetD.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd
  have hcoord : Computable fun q : (((ℕ × List (List ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
      q.1.1.2.getD q.2 z :=
    hgetZ.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd
  have hexp : Computable fun q : (((ℕ × List (List ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
      (q.1.1.1.2.getD q.1.2 ([], z)).1.getD q.2 0 :=
    hgetN.comp (Computable.fst.comp (ht.comp Computable.fst)) Computable.snd
  have hpow : Computable fun q : (((ℕ × List (List ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
      foldCode P.mul o (fun _ => q.1.1.2.getD q.2 z)
        ((q.1.1.1.2.getD q.1.2 ([], z)).1.getD q.2 0) :=
    computable_foldCode (α := (((ℕ × List (List ℕ × ℕ)) × List ℕ) × ℕ) × ℕ)
      (len := fun q => (q.1.1.1.2.getD q.1.2 ([], z)).1.getD q.2 0)
      (init := fun _ => o) (term := fun q _ => q.1.1.2.getD q.2 z) hmul hexp
      (Computable.const o) (hcoord.comp Computable.fst).to₂
  have hmono : Computable fun b : ((ℕ × List (List ℕ × ℕ)) × List ℕ) × ℕ =>
      foldCode P.mul (b.1.1.2.getD b.2 ([], z)).2
        (fun i => foldCode P.mul o (fun _ => b.1.2.getD i z)
          ((b.1.1.2.getD b.2 ([], z)).1.getD i 0))
        b.1.1.1 :=
    computable_foldCode (α := ((ℕ × List (List ℕ × ℕ)) × List ℕ) × ℕ) (len := fun b => b.1.1.1)
      (init := fun b => (b.1.1.2.getD b.2 ([], z)).2)
      (term := fun b i => foldCode P.mul o (fun _ => b.1.2.getD i z)
        ((b.1.1.2.getD b.2 ([], z)).1.getD i 0))
      hmul (Computable.fst.comp (Computable.fst.comp Computable.fst)) (Computable.snd.comp ht)
      hpow.to₂
  exact (computable_foldCode (α := (ℕ × List (List ℕ × ℕ)) × List ℕ)
    (len := fun a => a.1.2.length) (init := fun _ => z)
    (term := fun a j => foldCode P.mul (a.1.2.getD j ([], z)).2
        (fun i => foldCode P.mul o (fun _ => a.2.getD i z) ((a.1.2.getD j ([], z)).1.getD i 0))
        a.1.1)
    hadd (Computable.list_length.comp (Computable.snd.comp Computable.fst)) (Computable.const z)
    hmono.to₂).to₂

/-- Hilbert's tenth problem over any computably presented field is recursively enumerable:
the YES instances are found by search over codes of points.
Catalogue: nt-def-hilbert-s-tenth-problem. -/
theorem rePred_hilbertTenthProblem :
    REPred fun c : ℕ × List (List ℕ × ℕ) =>
      (⟨c.1, P.decodePoly c.1 c.2⟩ : Σ n : ℕ, MvPolynomial (Fin n) k) ∈ hilbertTenthProblem k := by
  obtain ⟨z, hz⟩ := P.surjective 0
  obtain ⟨o, ho⟩ := P.surjective 1
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1 P.computable_eq
  have hg : Computable fun p : (ℕ × List (List ℕ × ℕ)) × ℕ =>
      f (P.evalCode z o p.1 (Denumerable.ofNat (List ℕ) p.2), z) :=
    hf.comp (((P.computable_evalCode z o).comp Computable.fst
      ((Primrec.ofNat (List ℕ)).to_comp.comp Computable.snd)).pair (Computable.const z))
  have hQ : ∀ c m, f (P.evalCode z o c (Denumerable.ofNat (List ℕ) m), z) = true ↔
      eval (fun i : Fin c.1 => P.decode ((Denumerable.ofNat (List ℕ) m).getD i z))
        (P.decodePoly c.1 c.2) = 0 := by
    intro c m
    have := congrFun hfe (P.evalCode z o c (Denumerable.ofNat (List ℕ) m), z)
    simp only [eq_iff_iff] at this
    rw [← this, decode_evalCode P hz ho, hz]
  refine ((Partrec.rfind (p := fun c m => Part.some
    (f (P.evalCode z o c (Denumerable.ofNat (List ℕ) m), z))) hg.to₂.partrec₂).dom_re).of_eq
    fun c => ?_
  show (Nat.rfind _).Dom ↔ ∃ a : Fin c.1 → k, eval a (P.decodePoly c.1 c.2) = 0
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 h
    have hs := Nat.rfind_spec hm
    rw [Part.mem_some_iff] at hs
    exact ⟨_, (hQ c m).1 hs.symm⟩
  · rintro ⟨a, ha⟩
    choose d hd using fun i => P.surjective (a i)
    have hm : f (P.evalCode z o c (Denumerable.ofNat (List ℕ) (Encodable.encode (List.ofFn d))),
        z) = true := by
      have hpt : (fun i : Fin c.1 => P.decode ((List.ofFn d).getD i z)) = a :=
        funext fun i => by simp [hd]
      rw [hQ, Denumerable.ofNat_encode, hpt]
      exact ha
    obtain ⟨n, hn, -⟩ := Nat.rfind_min' (p := fun m =>
      f (P.evalCode z o c (Denumerable.ofNat (List ℕ) m), z)) hm
    exact Part.dom_iff_mem.2 ⟨n, hn⟩

end ComputableFieldPresentation

end MvPolynomial

namespace WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K]

/-- Every curve has good reduction outside the set of all primes (no condition).
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
theorem hasGoodReductionOutside_univ (W : WeierstrassCurve K) :
    W.HasGoodReductionOutside Set.univ :=
  fun v hv => absurd (Set.mem_univ v) hv

/-- Good reduction outside `S` implies good reduction outside any `T ⊇ S`.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
theorem HasGoodReductionOutside.mono {S T : Set (HeightOneSpectrum (𝓞 K))} (hST : S ⊆ T)
    {W : WeierstrassCurve K} (h : W.HasGoodReductionOutside S) : W.HasGoodReductionOutside T :=
  fun v hv => h v fun hS => hv (hST hS)

/-- For `S` all primes the `S`-integral points are all the affine points.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
theorem sIntegralPoints_univ (W : WeierstrassCurve K) :
    W.sIntegralPoints Set.univ = {P | W.toAffine.Equation P.1 P.2} := by
  ext P
  refine ⟨fun h => h.1, fun h => ⟨h, fun v hv => absurd (Set.mem_univ v) hv,
    fun v hv => absurd (Set.mem_univ v) hv⟩⟩

/-- `(2, 3)` is an integral point of `y² = x³ + 1` over `ℚ`.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
theorem two_three_mem_sIntegralPoints :
    ((2 : ℚ), (3 : ℚ)) ∈ (mordellCurve (1 : ℚ)).sIntegralPoints ∅ := by
  refine ⟨?_, ofNat_mem _ 2, ofNat_mem _ 3⟩
  rw [Affine.equation_iff]
  simp [short]
  norm_num

/-- A prime of `𝓞 ℚ` (one above `2`). -/
theorem nonempty_heightOneSpectrum_rat : Nonempty (HeightOneSpectrum (𝓞 ℚ)) := by
  have h2 : ¬ IsUnit (2 : 𝓞 ℚ) := fun h => by
    have := h.map Rat.ringOfIntegersEquiv
    rw [map_ofNat, Int.isUnit_iff] at this
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 ℚ)})
    (Ideal.span_singleton_ne_top h2)
  refine ⟨⟨M, hM.isPrime, fun hb => ?_⟩⟩
  have : (2 : 𝓞 ℚ) ∈ M := hle (Ideal.subset_span rfl)
  rw [hb, Ideal.mem_bot] at this
  exact two_ne_zero this

/-- A curve with `Δ = 0` has no good reduction at any finite place. -/
theorem not_hasGoodReduction_minimalAt_of_Δ_eq_zero {W : WeierstrassCurve K} (hW : W.Δ = 0)
    (v : HeightOneSpectrum (𝓞 K)) :
    ¬ (W.minimalAt v).HasGoodReduction (v.adicCompletionIntegers K) := by
  intro h
  have h1 := h.goodReduction
  rw [minimalAt, minimal, variableChange_Δ, baseChange, map_Δ, hW, map_zero, mul_zero,
    map_zero] at h1
  exact zero_ne_one h1

/-- The singular curve `y² = x³` does not have good reduction outside `∅`: `Δ = 0` (it is not an
elliptic curve), so good reduction fails at every prime.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
theorem not_hasGoodReductionOutside_mordellCurve_zero :
    ¬ (mordellCurve (0 : ℚ)).HasGoodReductionOutside ∅ := by
  obtain ⟨v⟩ := nonempty_heightOneSpectrum_rat
  refine fun h => not_hasGoodReduction_minimalAt_of_Δ_eq_zero ?_ v (h v (Set.notMem_empty v))
  simp [short, Δ, b₂, b₄, b₆, b₈]

omit [NumberField K] in
/-- `(j(j − 1728), j(j − 1728)²)` lies on `y² = x³ − 1728 w`, `w = j²(j − 1728)³`.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
theorem sixthPowerPoint_equation (W : WeierstrassCurve K) [W.IsElliptic] :
    (mordellCurve (-1728 * W.sixthPowerParameter)).toAffine.Equation
      W.sixthPowerPoint.1 W.sixthPowerPoint.2 := by
  rw [Affine.equation_iff]
  simp only [sixthPowerPoint, sixthPowerParameter, short]
  ring

omit [NumberField K] in
/-- For `j ≠ 0, 1728` the point recovers the `j`-invariant: `x³ / w = j`.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
theorem sixthPowerPoint_fst_pow_three_div (W : WeierstrassCurve K) [W.IsElliptic]
    (h0 : W.j ≠ 0) (h1728 : W.j ≠ 1728) :
    W.sixthPowerPoint.1 ^ 3 / W.sixthPowerParameter = W.j := by
  have h : W.j - 1728 ≠ 0 := sub_ne_zero.2 h1728
  simp only [sixthPowerPoint, sixthPowerParameter]
  field_simp

end WeierstrassCurve

namespace WeierstrassCurve

section DVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- An integral model with unit discriminant makes the minimal model have good
reduction. -/
theorem hasGoodReduction_minimal_of_isIntegral (W : WeierstrassCurve L) [hI : IsIntegral R W]
    (hΔ : valuation L (maximalIdeal R) W.Δ = 1) : (W.minimal R).HasGoodReduction R := by
  have hm : IsMinimal R (W.minimal R) := inferInstance
  refine { toIsMinimal := hm, goodReduction := ?_ }
  set C := (W.exists_isMinimal R).choose
  have hC : C⁻¹ • W.minimal R = W := by rw [minimal, ← mul_smul, inv_mul_cancel, one_smul]
  have hmax := hm.val_Δ_maximal
  have hle : valuation_Δ_aux R ((1 : VariableChange L) • W.minimal R) ≤
      valuation_Δ_aux R (C⁻¹ • W.minimal R) := by
    refine Subtype.coe_le_coe.1 ?_
    rw [hC, valuation_Δ_aux_eq_of_isIntegral R W, hΔ]
    exact (valuation_Δ_aux R _).2
  have h : valuation_Δ_aux R (C⁻¹ • W.minimal R) ≤
      valuation_Δ_aux R ((1 : VariableChange L) • W.minimal R) :=
    hmax.2 (j := C⁻¹) (show IsIntegral R (C⁻¹ • W.minimal R) by rw [hC]; exact hI) hle
  replace h := Subtype.coe_le_coe.2 h
  rw [hC, one_smul, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, hΔ] at h
  obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (W.minimal R)
  rw [← hr] at h ⊢
  exact le_antisymm (valuation_le_one _ _) h

end DVR

open IsDiscreteValuationRing in
/-- `y² = x³ + 1` over `ℚ` (`Δ = −432 = −2⁴3³`) has good reduction outside the primes `2` and `3`
(the primes `v` with `6 ∈ v`): there the equation is integral with unit discriminant, so the
minimal model has good reduction.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
theorem hasGoodReductionOutside_mordellCurve_one :
    (mordellCurve (1 : ℚ)).HasGoodReductionOutside {v | (6 : 𝓞 ℚ) ∈ v.asIdeal} := by
  intro v hv
  have h6 : (-432 : 𝓞 ℚ) ∉ v.asIdeal := fun h => by
    have h' : (6 : 𝓞 ℚ) * (6 * (6 * 2)) ∈ v.asIdeal := by
      rw [show (6 : 𝓞 ℚ) * (6 * (6 * 2)) = -(-432) by norm_num]; exact v.asIdeal.neg_mem h
    rcases v.isPrime.mem_or_mem h' with h | h
    · exact hv h
    rcases v.isPrime.mem_or_mem h with h | h
    · exact hv h
    rcases v.isPrime.mem_or_mem h with h | h
    · exact hv h
    · exact hv (show (6 : 𝓞 ℚ) = 2 * 3 by norm_num ▸ v.asIdeal.mul_mem_right 3 h)
  have hu : IsUnit (-432 : v.adicCompletionIntegers ℚ) := by
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have h1 : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ (-432)) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem v).2 h6
    have h2 := (HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) (v := v)
      (-432 : 𝓞 ℚ)).trans h1
    have h3 : ((-432 : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
        algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) (-432) := by
      rw [map_neg, map_ofNat]; push_cast; rfl
    rw [h3]
    exact h2
  have hI : ((mordellCurve (1 : ℚ)).baseChange (v.adicCompletion ℚ)).IsIntegral
      (v.adicCompletionIntegers ℚ) :=
    isIntegral_of_exists_lift _ ⟨0, by simp [baseChange, short]⟩ ⟨0, by simp [baseChange, short]⟩
      ⟨0, by simp [baseChange, short]⟩ ⟨0, by simp [baseChange, short]⟩
      ⟨1, by simp [baseChange, short]⟩
  refine hasGoodReduction_minimal_of_isIntegral _ _ ?_
  have hΔ : ((mordellCurve (1 : ℚ)).baseChange (v.adicCompletion ℚ)).Δ =
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) (-432) := by
    rw [map_neg, map_ofNat]
    simp [baseChange, short, Δ, b₂, b₄, b₆, b₈]
    norm_num
  rw [hΔ, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact fun h => (IsLocalRing.mem_maximalIdeal _).1 h hu

end WeierstrassCurve

section LinearSymmetricSpace

/-- The cone `ℝ_{>0}` of positive definite `1 × 1` forms. -/
def posRealCone : SelfAdjointHomogeneousCone ℝ where
  carrier := Set.Ioi 0
  isOpen := isOpen_Ioi
  nonempty := Set.nonempty_Ioi
  convex := convex_Ioi 0
  smul_mem t ht x hx := by
    simp only [Set.mem_Ioi, smul_eq_mul] at hx ⊢
    exact mul_pos ht hx
  selfDual := by
    rw [closure_Ioi]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ici, RCLike.inner_apply, conj_trivial]
    refine ⟨fun h => by simpa using h 1 one_pos, fun hy x hx => mul_nonneg hy hx.le⟩
  homogeneous x hx y hy := by
    simp only [Set.mem_Ioi] at hx hy
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (y / x) (div_pos hy hx).ne'),
      ?_, ?_⟩
    · ext z
      simp only [Set.mem_image, Set.mem_Ioi, ContinuousLinearEquiv.unitsEquivAut_apply,
        Units.val_mk0]
      refine ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ mul_pos hw (div_pos hy hx), fun hz =>
        ⟨z * (x / y), mul_pos hz (div_pos hx hy), ?_⟩⟩
      field_simp
    · simp only [ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]
      field_simp

/-- The linear symmetric space of `ℝ_{>0}` (that of `SL₁(ℝ)`, i.e. `SL₁(ℝ)/SO(1)`) is a point.
Catalogue: nt-def-linear-symmetric-space. -/
theorem linearSymmetricSpace_posRealCone :
    Subsingleton (LinearSymmetricSpace posRealCone) ∧
      Nonempty (LinearSymmetricSpace posRealCone) := by
  refine ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk _ ⟨1, (one_pos : (0 : ℝ) < 1)⟩⟩⟩
  induction p using Quotient.inductionOn with | h x => ?_
  induction q using Quotient.inductionOn with | h y => ?_
  have hx : (0 : ℝ) < x := x.2
  have hy : (0 : ℝ) < y := y.2
  refine Quotient.sound ⟨y / x, div_pos hy hx, ?_⟩
  simp only [smul_eq_mul]
  field_simp

/-- The whole line `ℝ` is not a self-adjoint homogeneous cone (its dual is `{0}`).
Catalogue: nt-def-linear-symmetric-space. -/
theorem not_exists_selfAdjointHomogeneousCone_univ :
    ¬ ∃ C : SelfAdjointHomogeneousCone ℝ, C.carrier = Set.univ := by
  rintro ⟨C, hC⟩
  have h : (1 : ℝ) ∈ {y | ∀ x ∈ C.carrier, 0 ≤ ⟪x, y⟫} := by
    rw [C.selfDual, hC, closure_univ]
    trivial
  have h' := h (-1) (hC ▸ Set.mem_univ _)
  simp only [RCLike.inner_apply, conj_trivial] at h'
  norm_num at h'

/-- The open positive orthant `{x | ∀ i, 0 < xᵢ}` of `ℝ^ι`. -/
def posOrthant (ι : Type*) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, 0 < x i}

theorem closure_posOrthant {ι : Type*} [Fintype ι] :
    closure (posOrthant ι) = {y : EuclideanSpace ℝ ι | ∀ i, 0 ≤ y i} := by
  refine Set.Subset.antisymm (closure_minimal (fun x hx i => (hx i).le) ?_) fun y hy => ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  · have h0 : (0 : ℝ) ∈ closure (Set.Ioi 0) := by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl
    have h := map_mem_closure (t := posOrthant ι)
      (f := fun t : ℝ => y + t • WithLp.toLp 2 (fun _ : ι => (1 : ℝ)))
      (by fun_prop) h0 fun t ht i => by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one]
        linarith [hy i, Set.mem_Ioi.1 ht]
    simpa using h

theorem inner_dual_posOrthant {ι : Type*} [Fintype ι] :
    {y : EuclideanSpace ℝ ι | ∀ x ∈ posOrthant ι, 0 ≤ ⟪x, y⟫} = closure (posOrthant ι) := by
  classical
  rw [closure_posOrthant]
  ext y
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hy i => ?_, fun hy x hx => ?_⟩
  · have h0 : (0 : ℝ) ∈ closure (Set.Ioi 0) := by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl
    have hc : IsClosed {z : EuclideanSpace ℝ ι | 0 ≤ ⟪z, y⟫} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    have h := map_mem_closure (t := {z : EuclideanSpace ℝ ι | 0 ≤ ⟪z, y⟫})
      (f := fun t : ℝ => EuclideanSpace.single i 1 + t • WithLp.toLp 2 (fun _ : ι => (1 : ℝ)))
      (by fun_prop) h0 fun t ht => hy _ fun j => by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one,
          PiLp.single_apply]
        have := Set.mem_Ioi.1 ht
        split_ifs <;> linarith
    rw [hc.closure_eq] at h
    simpa [EuclideanSpace.inner_single_left] using h
  · rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ => by
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_nonneg (hy i) (hx i).le

/-- The diagonal scaling `x ↦ (cᵢ xᵢ)ᵢ` by nonzero reals. -/
def diagScale {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 fun i => c i * v i
      invFun := fun v => WithLp.toLp 2 fun i => (c i)⁻¹ * v i
      map_add' := fun v w => by ext i; simp [mul_add]
      map_smul' := fun a v => by ext i; simp; ring
      left_inv := fun v => by ext i; simp [hc i]
      right_inv := fun v => by ext i; simp [hc i] }

theorem diagScale_apply {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (v : EuclideanSpace ℝ ι) (i : ι) :
    diagScale c hc v i = c i * v i := rfl

/-- The open positive orthant of `ℝ^ι` as a self-adjoint homogeneous cone: self-dual for the
standard inner product, and `Aut(C)` contains the diagonal scalings, which act transitively. -/
def posOrthantCone (ι : Type*) [Fintype ι] [Nonempty ι] :
    SelfAdjointHomogeneousCone (EuclideanSpace ℝ ι) where
  carrier := posOrthant ι
  isOpen := by
    simp only [posOrthant, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  nonempty := ⟨WithLp.toLp 2 fun _ => 1, fun i => by simp⟩
  convex := by
    intro x hx y hy a b ha hb hab i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases ha.lt_or_eq with ha' | rfl
    · nlinarith [hx i, hy i, mul_pos ha' (hx i), mul_nonneg hb (hy i).le]
    · simp only [zero_add] at hab; subst hab; simpa using hy i
  smul_mem t ht x hx i := by simpa using mul_pos ht (hx i)
  selfDual := inner_dual_posOrthant
  homogeneous x hx y hy := by
    refine ⟨diagScale (fun i => y i / x i) fun i => (div_pos (hy i) (hx i)).ne', ?_, ?_⟩
    · ext z
      refine ⟨?_, fun hz => ⟨WithLp.toLp 2 fun i => x i / y i * z i, fun i => ?_, ?_⟩⟩
      · rintro ⟨w, hw, rfl⟩ i
        rw [diagScale_apply]
        exact mul_pos (div_pos (hy i) (hx i)) (hw i)
      · simpa using mul_pos (div_pos (hx i) (hy i)) (hz i)
      · ext i
        rw [diagScale_apply]
        have := (hx i).ne'
        have := (hy i).ne'
        field_simp
    · ext i
      rw [diagScale_apply]
      exact div_mul_cancel₀ _ (hx i).ne'

/-- The positive quadrant `(ℝ_{>0})²` of `ℝ²`: the cone of positive definite Hermitian forms on
`K ⊗ ℝ = ℝ × ℝ` for a real quadratic field `K`, i.e. of `SL₁` over `K` (Stein §A.6.4); its linear
symmetric space is a line (see `linearSymmetricSpace_posQuadrantCone_nontrivial`).
Catalogue: nt-def-linear-symmetric-space. -/
def posQuadrantCone : SelfAdjointHomogeneousCone (EuclideanSpace ℝ (Fin 2)) :=
  posOrthantCone (Fin 2)

/-- The linear symmetric space of the positive quadrant has more than one point: the rays of
`(1, 1)` and `(1, 2)` differ.
Catalogue: nt-def-linear-symmetric-space. -/
theorem linearSymmetricSpace_posQuadrantCone_nontrivial :
    Nontrivial (LinearSymmetricSpace posQuadrantCone) := by
  have h1 : (WithLp.toLp 2 ![(1 : ℝ), 1]) ∈ posQuadrantCone.carrier := fun i => by
    fin_cases i <;> simp
  have h2 : (WithLp.toLp 2 ![(1 : ℝ), 2]) ∈ posQuadrantCone.carrier := fun i => by
    fin_cases i <;> simp
  refine ⟨Quotient.mk _ ⟨_, h1⟩, Quotient.mk _ ⟨_, h2⟩, fun h => ?_⟩
  obtain ⟨t, -, ht⟩ := Quotient.exact h
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) ht
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) ht
  simp at e0 e1
  rw [e0] at e1
  norm_num at e1

end LinearSymmetricSpace
