/-
The coefficient of a singular weight vector in the image of a word in divided powers.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.VevCommute
import Canon.Lemmas.QHolonomic.SimpleLie.Scheme
import Canon.Lemmas.QHolonomic.MultisumAffine

/-!
# Normal ordering of words in divided powers on a singular vector

Let `w` be a word in the divided powers `E_i^(a)`, `F_i^(a)` of a quantum group of finite type
whose exponents are affine forms in parameters `κ`, and let `η` be a singular vector of weight
`λ` in a module in matrix form.  Then `w(κ) η` is `Φ(λ, κ) η` plus a sum of vectors of weights
other than `λ`, where `Φ` is a multisum of a `q`-proper function of `λ` and `κ` that does not
depend on the module (`QuantumGroup.exists_vev`).

The word is brought to normal order by exchanging adjacent letters `E_i^(a) F_j^(b)`: for
`i ≠ j` they commute, and for `i = j` the rule
`E_i^(a) F_i^(b) y = ∑_t [μ_i + a - b choose t] F_i^(b - t) E_i^(a - t) y` on vectors `y` of
weight `μ` replaces the word by a word with one more parameter `t`, summed against a Gaussian
binomial coefficient, which is `q`-proper.  Each exchange removes one inversion (a letter `E`
before a letter `F`).  A word without inversions is a word in the `F`s followed by a word in the
`E`s; on `η` it gives `η` when all exponents vanish and a vector of another weight (or zero)
otherwise, the simple roots of a datum of finite type being linearly independent.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QuantumGroup

open QHolonomic

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)

/-! ### Inversions -/

/-- The number of inversions of a list of Booleans: the pairs of a `true` before a `false`. -/
def invCount : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then l.count false else 0) + invCount l

/-- Exchanging an adjacent pair `true, false` removes one inversion. -/
theorem invCount_append_true_false (l₁ l₂ : List Bool) :
    invCount (l₁ ++ true :: false :: l₂) = invCount (l₁ ++ false :: true :: l₂) + 1 := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, invCount, if_true, Bool.false_eq_true, if_false,
      List.count_cons_self]
    omega
  | cons b l ih =>
    simp only [List.cons_append, invCount, ih, List.count_append, List.count_cons_self,
      List.count_cons_of_ne (by decide : true ≠ false)]
    omega

/-- A list of letters has an adjacent pair of a letter `E` followed by a letter `F`, or it
consists of letters `F` followed by letters `E`. -/
theorem exists_adjacent_or_sorted {α : Type*} (l : List (Bool × α)) :
    (∃ l₁ x y l₂, l = l₁ ++ x :: y :: l₂ ∧ x.1 = true ∧ y.1 = false) ∨
      ∃ l₁ l₂, l = l₁ ++ l₂ ∧ (∀ x ∈ l₁, x.1 = false) ∧ ∀ x ∈ l₂, x.1 = true := by
  induction l with
  | nil => exact Or.inr ⟨[], [], rfl, by simp, by simp⟩
  | cons z l ih =>
    rcases ih with ⟨l₁, x, y, l₂, rfl, hx, hy⟩ | ⟨l₁, l₂, rfl, h₁, h₂⟩
    · exact Or.inl ⟨z :: l₁, x, y, l₂, rfl, hx, hy⟩
    · by_cases hz : z.1 = true
      · cases l₁ with
        | nil =>
          refine Or.inr ⟨[], z :: l₂, rfl, by simp, fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hz
          · exact h₂ x hx
        | cons y l₁ =>
          exact Or.inl ⟨[], z, y, l₁ ++ l₂, rfl, hz, h₁ y List.mem_cons_self⟩
      · refine Or.inr ⟨z :: l₁, l₂, rfl, fun x hx => ?_, h₂⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · simpa using hz
        · exact h₁ x hx

/-! ### Parametrised words -/

variable {V : Type*}

omit [Fintype I] [DecidableEq I] in
/-- The letters of a value of a parametrised word have the kinds of its letters. -/
theorem PWord.fst_of_mem_eval {w : PWord I V} {b : Bool} (h : ∀ l ∈ w, l.1 = b) (κ : V → ℤ) :
    ∀ l ∈ w.eval κ, l.1 = b := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact h l' hl'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-! ### Words without inversions -/

/-- On a singular vector a word in the `E_i^(a)` is the identity when all its exponents vanish
and zero otherwise. -/
theorem wordElt_mulVec_of_isSingular {η : ι → K} (hη : IsSingular C s ρ η)
    {w : List (Letter I)} (hE : ∀ l ∈ w, l.1 = true) :
    (ρ (wordElt C s w)).mulVec η = (w.map fun l => kron K l.2.2).prod • η := by
  induction w with
  | nil => simp
  | cons l w ih =>
    obtain ⟨b, i, a⟩ := l
    have hb : b = true := hE (b, i, a) List.mem_cons_self
    subst hb
    rw [wordElt_cons, map_mul, ← Matrix.mulVec_mulVec,
      ih fun l hl => hE l (List.mem_cons_of_mem _ hl), Matrix.mulVec_smul,
      letterElt_E_mulVec_of_isSingular C s ρ hη, List.map_cons, List.prod_cons]
    by_cases ha : a = 0
    · simp [kron, ha]
    · simp [kron, ha]

omit [Fintype I] [DecidableEq I] in
/-- The product of the Kronecker deltas of the exponents of a word is `1` when all exponents
vanish. -/
theorem prod_kron_eq_one {w : List (Letter I)} (h : ∀ l ∈ w, l.2.2 = 0) :
    (w.map fun l => kron K l.2.2).prod = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  simp [kron, h l hl]

omit [Fintype I] [DecidableEq I] in
/-- The product of the Kronecker deltas of the exponents of a word is `0` when some exponent
does not vanish. -/
theorem prod_kron_eq_zero {w : List (Letter I)} (h : ∃ l ∈ w, l.2.2 ≠ 0) :
    (w.map fun l => kron K l.2.2).prod = 0 := by
  obtain ⟨l, hl, hl0⟩ := h
  exact List.prod_eq_zero (List.mem_map.2 ⟨l, hl, by simp [kron, hl0]⟩)

/-! ### The coefficient of the singular vector -/

/-- `Φ` gives the coefficient of the singular vector for the parametrised word `w`: for every
module in matrix form, every singular vector `η` of weight `λ` and all values `κ` of the
parameters, `w(κ) η - Φ(λ, κ) η` is a sum of vectors of weights other than `λ`. -/
def IsVev {V : Type} (w : PWord I V) (Φ : ((I ⊕ V) → ℤ) → K) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (lam : I → ℤ)
    (η : ι → K), IsWeightVector C s ρ lam η → IsSingular C s ρ η → ∀ κ : V → ℤ,
      (ρ (wordElt C s (w.eval κ))).mulVec η - Φ (Sum.elim lam κ) • η ∈
        ⨆ ν : {ν : I → ℤ // ν ≠ lam}, weightVectors C s ρ ν

section Sorted

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The product of the Kronecker deltas of the exponents of a parametrised word with affine
exponents is a `q`-proper function of the weight and the parameters. -/
theorem isQProper_prod_kron (hv : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {w : PWord I V} (hw : w.IsAff) :
    IsQProper s (fun x : (I ⊕ V) → ℤ =>
      (w.map fun l => kron K (l.2.2 (x ∘ Sum.inr))).prod) := by
  classical
  induction w with
  | nil => simpa using isQProper_const (ι := I ⊕ V) s (1 : K)
  | cons l w ih =>
    have h1 : IsQProper s (fun x : (I ⊕ V) → ℤ => kron K (l.2.2 (x ∘ Sum.inr))) :=
      (isQProperOne_kron s hv).comp_aff ((hw l List.mem_cons_self).comp_reindex Sum.inr)
    have h2 := h1.mul (ih fun l hl => hw l (List.mem_cons_of_mem _ hl))
    have h3 : (fun x : (I ⊕ V) → ℤ =>
        (List.map (fun l => kron K (l.2.2 (x ∘ Sum.inr))) (l :: w)).prod) =
        (fun x : (I ⊕ V) → ℤ => kron K (l.2.2 (x ∘ Sum.inr))) *
          fun x : (I ⊕ V) → ℤ => (w.map fun l => kron K (l.2.2 (x ∘ Sum.inr))).prod := by
      funext x
      simp
    rw [h3]
    exact h2

omit [Fintype V] [DecidableEq V] in
/-- For a word in the `F`s followed by a word in the `E`s, the product of the Kronecker deltas of
all exponents gives the coefficient of the singular vector, for a datum of finite type. -/
theorem isVev_of_sorted (hC : C.IsFiniteType) {w₁ w₂ : PWord I V}
    (h₁ : ∀ l ∈ w₁, l.1 = false) (h₂ : ∀ l ∈ w₂, l.1 = true) :
    IsVev C s (w₁ ++ w₂)
      (fun x => ((w₁ ++ w₂).map fun l => kron K (l.2.2 (x ∘ Sum.inr))).prod) := by
  intro ι _ _ ρ lam η hwt hsing κ
  have hW₂ : (ρ (wordElt C s (w₂.eval κ))).mulVec η =
      ((w₂.eval κ).map fun l => kron K l.2.2).prod • η :=
    wordElt_mulVec_of_isSingular C s ρ hsing (PWord.fst_of_mem_eval h₂ κ)
  have hprod : ((w₁ ++ w₂).map fun l =>
      kron K (l.2.2 ((Sum.elim lam κ : I ⊕ V → ℤ) ∘ Sum.inr))).prod
      = ((w₁.eval κ).map fun l => kron K l.2.2).prod *
        ((w₂.eval κ).map fun l => kron K l.2.2).prod := by
    simp [PWord.eval, List.map_map, Function.comp_def]
  beta_reduce
  rw [PWord.eval_append, wordElt_append, map_mul, ← Matrix.mulVec_mulVec, hW₂,
    Matrix.mulVec_smul, hprod]
  by_cases h0 : ∀ l ∈ w₁.eval κ, l.2.2 = 0
  · rw [wordElt_eq_one_of_forall_eq_zero C s h0, map_one, Matrix.one_mulVec,
      prod_kron_eq_one h0, one_mul, sub_self]
    exact Submodule.zero_mem _
  · rw [not_forall] at h0
    obtain ⟨l, hl⟩ := h0
    rw [Classical.not_imp] at hl
    rw [prod_kron_eq_zero ⟨l, hl.1, hl.2⟩, zero_mul, zero_smul, sub_zero]
    refine Submodule.smul_mem _ _ ?_
    by_cases hneg : ∃ l ∈ w₁.eval κ, l.2.2 < 0
    · obtain ⟨l', hl', hl'0⟩ := hneg
      rw [wordElt_eq_zero_of_neg C s hl' hl'0, map_zero, Matrix.zero_mulVec]
      exact Submodule.zero_mem _
    · have hnn : ∀ l ∈ w₁.eval κ, 0 ≤ l.2.2 := by
        intro l hl
        by_contra hc
        exact hneg ⟨l, hl, not_le.1 hc⟩
      have hne := wordWeight_ne_zero C hC (PWord.fst_of_mem_eval h₁ κ) hnn ⟨l, hl.1, hl.2⟩
      exact Submodule.mem_iSup_of_mem
        (⟨lam + wordWeight C (w₁.eval κ), by simpa using hne⟩ : {ν : I → ℤ // ν ≠ lam})
        (wordElt_mulVec_mem_weightVectors C s ρ hwt _)

end Sorted

/-! ### Exchanging two adjacent letters -/

section Exchange

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Exchanging an adjacent pair `E_i^(a) F_j^(b)` with `i ≠ j` does not change the coefficient of
the singular vector. -/
theorem IsVev.of_swap {w₁ w₂ : PWord I V} {i j : I} (hij : i ≠ j) (a b : (V → ℤ) → ℤ)
    {Φ : ((I ⊕ V) → ℤ) → K}
    (h : IsVev C s (w₁ ++ (false, j, b) :: (true, i, a) :: w₂) Φ) :
    IsVev C s (w₁ ++ (true, i, a) :: (false, j, b) :: w₂) Φ := by
  intro ι _ _ ρ lam η hwt hsing κ
  have h' := h ρ lam η hwt hsing κ
  have e : wordElt C s (PWord.eval (w₁ ++ (true, i, a) :: (false, j, b) :: w₂) κ) =
      wordElt C s (PWord.eval (w₁ ++ (false, j, b) :: (true, i, a) :: w₂) κ) := by
    have e1 : PWord.eval (w₁ ++ (true, i, a) :: (false, j, b) :: w₂) κ =
        w₁.eval κ ++ (true, i, a κ) :: (false, j, b κ) :: w₂.eval κ := by
      simp [PWord.eval]
    have e2 : PWord.eval (w₁ ++ (false, j, b) :: (true, i, a) :: w₂) κ =
        w₁.eval κ ++ (false, j, b κ) :: (true, i, a κ) :: w₂.eval κ := by
      simp [PWord.eval]
    rw [e1, e2, wordElt_append, wordElt_append, wordElt_cons, wordElt_cons, wordElt_cons,
      wordElt_cons, ← mul_assoc (letterElt C s (true, i, a κ)),
      letterElt_E_mul_letterElt_F_of_ne C s hij, mul_assoc]
  rw [e]
  exact h'

/-- The weight of the commutation rule for an adjacent pair `E_i^(a) F_i^(b)` in front of the
word `w₂`, as a function of the weight `λ`, the parameters `κ` and the new parameter `t`: the
Gaussian binomial coefficient `[μ_i + a - b choose t]` at `v_i = s ^ e`, with `μ` the weight
`λ` plus the weight of `w₂`, cut off at `t ≤ a`. -/
def commCoeff (w₂ : PWord I V) (i : I) (a b : (V → ℤ) → ℤ) (e : ℕ) :
    (((I ⊕ V) ⊕ Unit) → ℤ) → K := fun z =>
  zBinom (s ^ e) (z (Sum.inl (Sum.inl i)) + wordWeight C (w₂.eval (z ∘ Sum.inl ∘ Sum.inr)) i +
      a (z ∘ Sum.inl ∘ Sum.inr) - b (z ∘ Sum.inl ∘ Sum.inr)) (z (Sum.inr ())) *
    heav K (a (z ∘ Sum.inl ∘ Sum.inr) - z (Sum.inr ()))

/-- The weight of the commutation rule is a `q`-proper function. -/
theorem isQProper_commCoeff (hv : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {w₂ : PWord I V}
    (hw₂ : w₂.IsAff) (i : I) {a b : (V → ℤ) → ℤ} (ha : IsAff a) (hb : IsAff b) {e : ℕ}
    (he : e ≠ 0) : IsQProper s (commCoeff C s w₂ i a b e) := by
  have hτ : IsAff (fun z : ((I ⊕ V) ⊕ Unit) → ℤ => z (Sum.inr ())) := isAff_coord _
  have ha' : IsAff (fun z : ((I ⊕ V) ⊕ Unit) → ℤ => a (z ∘ Sum.inl ∘ Sum.inr)) :=
    ha.comp_reindex (Sum.inl ∘ Sum.inr)
  have hb' : IsAff (fun z : ((I ⊕ V) ⊕ Unit) → ℤ => b (z ∘ Sum.inl ∘ Sum.inr)) :=
    hb.comp_reindex (Sum.inl ∘ Sum.inr)
  have hw' : IsAff (fun z : ((I ⊕ V) ⊕ Unit) → ℤ =>
      wordWeight C (w₂.eval (z ∘ Sum.inl ∘ Sum.inr)) i) :=
    (isAff_wordWeight_eval C hw₂ i).comp_reindex (Sum.inl ∘ Sum.inr)
  have hm := (((isAff_coord (ι := (I ⊕ V) ⊕ Unit) (Sum.inl (Sum.inl i))).add hw').add ha').sub hb'
  exact (isQProper_zBinom_aff s hv he hm hτ).mul ((isQProperOne_heav s hv).comp_aff (ha'.sub hτ))

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
/-- The weight of the commutation rule vanishes unless `0 ≤ t ≤ a`. -/
theorem commCoeff_ne_zero {w₂ : PWord I V} {i : I} {a b : (V → ℤ) → ℤ} {e : ℕ}
    {z : ((I ⊕ V) ⊕ Unit) → ℤ} (h : commCoeff C s w₂ i a b e z ≠ 0) :
    0 ≤ z (Sum.inr ()) ∧ z (Sum.inr ()) ≤ a (z ∘ Sum.inl ∘ Sum.inr) := by
  constructor
  · by_contra hneg
    exact h (by rw [commCoeff, zBinom_of_neg _ _ (not_le.1 hneg), zero_mul])
  · by_contra hgt
    refine h ?_
    have : ¬ (0 ≤ a (z ∘ Sum.inl ∘ Sum.inr) - z (Sum.inr ())) := by omega
    rw [commCoeff, heav, if_neg this, mul_zero]

/-- The coefficient of the singular vector after the commutation rule: the sum over the new
parameter `t` of the coefficient `Φ'` of the word with the pair `E_i^(a) F_i^(b)` replaced by
`F_i^(b - t) E_i^(a - t)`, against the weight of the rule. -/
def commVev (w₂ : PWord I V) (i : I) (a b : (V → ℤ) → ℤ) (e : ℕ)
    (Φ' : ((I ⊕ (V ⊕ Unit)) → ℤ) → K) : ((I ⊕ V) → ℤ) → K := fun x =>
  ∑ᶠ τ : Unit → ℤ, (fun z : ((I ⊕ V) ⊕ Unit) → ℤ => Φ' (z ∘ (Equiv.sumAssoc I V Unit).symm))
    (Sum.elim x τ) * commCoeff C s w₂ i a b e (Sum.elim x τ)

/-- The coefficient after the commutation rule is a multisum of a `q`-proper function when `Φ'`
is one. -/
theorem isQMultisum_commVev (hv : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {w₂ : PWord I V}
    (hw₂ : w₂.IsAff) (i : I) {a b : (V → ℤ) → ℤ} (ha : IsAff a) (hb : IsAff b) {e : ℕ}
    (he : e ≠ 0) {Φ' : ((I ⊕ (V ⊕ Unit)) → ℤ) → K} (hΦ' : IsQMultisum s Φ') :
    IsQMultisum s (commVev C s w₂ i a b e Φ') := by
  refine (hΦ'.comp_reindex (Equiv.sumAssoc I V Unit).symm).finsum_mul
    (isQProper_commCoeff C s hv hw₂ i ha hb he) fun x => ?_
  have hinj : Function.Injective fun τ : Unit → ℤ => τ () := fun τ τ' h => by
    funext u
    exact h
  refine ((Set.finite_Icc (0 : ℤ) (a (x ∘ Sum.inr))).preimage hinj.injOn).subset fun τ hτ => ?_
  have h := commCoeff_ne_zero C s (Function.mem_support.1 hτ)
  exact ⟨h.1, h.2⟩

omit [Fintype V] [DecidableEq V] in
/-- A sum over the lattice of one variable of a function supported in `[0, N)` is the sum over
the natural numbers below `N`. -/
theorem finsum_unit_eq_sum_range {M : Type*} [AddCommMonoid M] (g : (Unit → ℤ) → M) (N : ℕ)
    (h : ∀ τ, g τ ≠ 0 → 0 ≤ τ () ∧ τ () < N) :
    ∑ᶠ τ, g τ = ∑ t ∈ Finset.range N, g fun _ => (t : ℤ) := by
  classical
  have hinj : Function.Injective fun (t : ℕ) (_ : Unit) => (t : ℤ) := fun t t' h => by
    have h' : (t : ℤ) = (t' : ℤ) := congrFun h ()
    exact_mod_cast h'
  rw [finsum_eq_sum_of_support_subset g
    (s := (Finset.range N).image fun (t : ℕ) (_ : Unit) => (t : ℤ)), Finset.sum_image
      fun t _ t' _ h => hinj h]
  intro τ hτ
  obtain ⟨h0, h1⟩ := h τ (Function.mem_support.1 hτ)
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  refine ⟨(τ ()).toNat, by omega, ?_⟩
  funext u
  exact Int.toNat_of_nonneg h0

/-- The word after the commutation rule: the adjacent pair `E_i^(a) F_i^(b)` between the words
`w₁` and `w₂` is replaced by `F_i^(b - t) E_i^(a - t)`, with `t` a new parameter. -/
def PWord.commWord (w₁ w₂ : PWord I V) (i : I) (a b : (V → ℤ) → ℤ) : PWord I (V ⊕ Unit) :=
  PWord.comap w₁ (fun κ => κ ∘ Sum.inl) ++
    (false, i, fun κ => b (κ ∘ Sum.inl) - κ (Sum.inr ())) ::
      (true, i, fun κ => a (κ ∘ Sum.inl) - κ (Sum.inr ())) ::
        PWord.comap w₂ (fun κ => κ ∘ Sum.inl)

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
/-- The values of the word after the commutation rule. -/
theorem PWord.commWord_eval (w₁ w₂ : PWord I V) (i : I) (a b : (V → ℤ) → ℤ) (κ : V → ℤ)
    (τ : Unit → ℤ) :
    (PWord.commWord w₁ w₂ i a b).eval (Sum.elim κ τ) =
      w₁.eval κ ++ (false, i, b κ - τ ()) :: (true, i, a κ - τ ()) :: w₂.eval κ := by
  rw [PWord.commWord, PWord.eval_append, PWord.eval_comap, Sum.elim_comp_inl]
  simp [PWord.eval, PWord.comap, Function.comp_def]

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
/-- The word after the commutation rule has affine exponents. -/
theorem PWord.commWord_isAff {w₁ w₂ : PWord I V} (hw₁ : w₁.IsAff) (hw₂ : w₂.IsAff) (i : I)
    {a b : (V → ℤ) → ℤ} (ha : QHolonomic.IsAff a) (hb : QHolonomic.IsAff b) :
    (PWord.commWord w₁ w₂ i a b).IsAff := by
  have hc : ∀ w : PWord I V, w.IsAff →
      (PWord.comap w (fun κ : V ⊕ Unit → ℤ => κ ∘ Sum.inl)).IsAff := by
    intro w hw l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact (hw l' hl').comp_reindex Sum.inl
  have hτ : QHolonomic.IsAff (fun κ : V ⊕ Unit → ℤ => κ (Sum.inr ())) := isAff_coord _
  intro l hl
  rw [PWord.commWord, List.mem_append, List.mem_cons, List.mem_cons] at hl
  rcases hl with hl | rfl | rfl | hl
  · exact hc w₁ hw₁ l hl
  · exact (hb.comp_reindex Sum.inl).sub hτ
  · exact (ha.comp_reindex Sum.inl).sub hτ
  · exact hc w₂ hw₂ l hl

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
/-- The kinds of the letters of the word after the commutation rule. -/
theorem PWord.map_fst_commWord (w₁ w₂ : PWord I V) (i : I) (a b : (V → ℤ) → ℤ) :
    (PWord.commWord w₁ w₂ i a b).map Prod.fst =
      w₁.map Prod.fst ++ false :: true :: w₂.map Prod.fst := by
  simp [PWord.commWord, PWord.comap, Function.comp_def]

omit [Fintype V] [DecidableEq V] in
/-- The commutation rule for an adjacent pair `E_i^(a) F_i^(b)`: if `Φ'` gives the coefficient of
the singular vector for the word with the pair replaced by `F_i^(b - t) E_i^(a - t)`, then the
sum of `Φ'` against the weight of the rule gives it for the word itself. -/
theorem IsVev.of_comm (hv : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {w₁ w₂ : PWord I V} {i : I}
    {a b : (V → ℤ) → ℤ} {e : ℕ} (he0 : e ≠ 0) (he : (s ^ C.index) ^ C.d i = s ^ e)
    {Φ' : ((I ⊕ (V ⊕ Unit)) → ℤ) → K} (h : IsVev C s (PWord.commWord w₁ w₂ i a b) Φ') :
    IsVev C s (w₁ ++ (true, i, a) :: (false, i, b) :: w₂) (commVev C s w₂ i a b e Φ') := by
  intro ι _ _ ρ lam η hwt hsing κ
  have hq : ∀ n : ℕ, n ≠ 0 → ((s ^ C.index) ^ C.d i) ^ n ≠ 1 := by
    intro n hn
    rw [he, ← pow_mul, ← zpow_natCast]
    exact hv _ (by exact_mod_cast Nat.mul_ne_zero he0 hn)
  set m : ℤ := lam i + wordWeight C (w₂.eval κ) i + a κ - b κ with hm
  have hΦ : commVev C s w₂ i a b e Φ' (Sum.elim lam κ) =
      ∑ᶠ τ : Unit → ℤ, Φ' (Sum.elim lam (Sum.elim κ τ)) *
        (zBinom (s ^ e) m (τ ()) * heav K (a κ - τ ())) := by
    refine finsum_congr fun τ => ?_
    have e1 : (Sum.elim (Sum.elim lam κ) τ : (I ⊕ V) ⊕ Unit → ℤ) ∘
        (Equiv.sumAssoc I V Unit).symm = Sum.elim lam (Sum.elim κ τ) := by
      funext z
      rcases z with z | z | z <;> rfl
    beta_reduce
    rw [e1]
    rfl
  have hword : PWord.eval (w₁ ++ (true, i, a) :: (false, i, b) :: w₂) κ =
      w₁.eval κ ++ (true, i, a κ) :: (false, i, b κ) :: w₂.eval κ := by
    simp [PWord.eval]
  set y := (ρ (wordElt C s (w₂.eval κ))).mulVec η with hy
  have hymem : y ∈ weightVectors C s ρ (lam + wordWeight C (w₂.eval κ)) :=
    wordElt_mulVec_mem_weightVectors C s ρ hwt _
  have hLHS : (ρ (wordElt C s (PWord.eval (w₁ ++ (true, i, a) :: (false, i, b) :: w₂) κ))).mulVec η
      = (ρ (wordElt C s (w₁.eval κ))).mulVec
        ((ρ (letterElt C s (true, i, a κ) * letterElt C s (false, i, b κ))).mulVec y) := by
    rw [hword, wordElt_append, wordElt_cons, wordElt_cons,
      ← mul_assoc (letterElt C s (true, i, a κ)), map_mul, map_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  rw [hLHS, hΦ]
  rcases lt_or_ge (a κ) 0 with ha | ha
  · rw [letterElt_of_neg C s (l := (true, i, a κ)) ha, zero_mul, map_zero, Matrix.zero_mulVec,
      Matrix.mulVec_zero]
    have hz : ∀ τ : Unit → ℤ, Φ' (Sum.elim lam (Sum.elim κ τ)) *
        (zBinom (s ^ e) m (τ ()) * heav K (a κ - τ ())) = 0 := by
      intro τ
      rcases lt_or_ge (τ ()) 0 with hτ | hτ
      · rw [zBinom_of_neg _ _ hτ, zero_mul, mul_zero]
      · have : ¬ (0 ≤ a κ - τ ()) := by omega
        rw [heav, if_neg this, mul_zero, mul_zero]
    rw [finsum_congr hz, finsum_zero, zero_smul, sub_zero]
    exact Submodule.zero_mem _
  · have hcomm := letterElt_E_mul_letterElt_F_mulVec C s ρ i hq hymem ha (b κ)
    rw [he] at hcomm
    have hcoef : ∀ t : ℕ, (∏ j ∈ Finset.range t, (qInt (s ^ e) ((j : ℤ) + 1))⁻¹ *
        qInt (s ^ e) ((lam + wordWeight C (w₂.eval κ)) i + a κ - b κ - j)) =
        zBinom (s ^ e) m t := by
      intro t
      rw [zBinom_natCast s hv he0]
      rfl
    simp only [hcoef] at hcomm
    have hsupp : ∀ τ : Unit → ℤ, Φ' (Sum.elim lam (Sum.elim κ τ)) *
        (zBinom (s ^ e) m (τ ()) * heav K (a κ - τ ())) ≠ 0 →
        0 ≤ τ () ∧ τ () < (((a κ).toNat + 1 : ℕ) : ℤ) := by
      intro τ hτ
      have h1 := right_ne_zero_of_mul hτ
      have h2 : 0 ≤ τ () := by
        by_contra hneg
        exact left_ne_zero_of_mul h1 (zBinom_of_neg _ _ (not_le.1 hneg))
      have h3 : 0 ≤ a κ - τ () := by
        by_contra hneg
        exact right_ne_zero_of_mul h1 (by rw [heav, if_neg hneg])
      refine ⟨h2, ?_⟩
      push_cast
      omega
    rw [finsum_unit_eq_sum_range _ _ hsupp, hcomm, Matrix.mulVec_sum, Finset.sum_smul,
      ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun t ht => ?_
    have htle : (t : ℤ) ≤ a κ := by
      have := Finset.mem_range.1 ht
      omega
    have hheav : heav K (a κ - (t : ℤ)) = 1 := by
      rw [heav, if_pos (by omega)]
    have hX : (ρ (wordElt C s (w₁.eval κ))).mulVec
        ((ρ (letterElt C s (false, i, b κ - t) * letterElt C s (true, i, a κ - t))).mulVec y) =
        (ρ (wordElt C s ((PWord.commWord w₁ w₂ i a b).eval
          (Sum.elim κ fun _ => (t : ℤ))))).mulVec η := by
      rw [PWord.commWord_eval, hy]
      simp only [wordElt_append, wordElt_cons, map_mul, ← Matrix.mulVec_mulVec]
    have hIH := h ρ lam η hwt hsing (Sum.elim κ fun _ => (t : ℤ))
    rw [Matrix.mulVec_smul, hX, hheav, mul_one, mul_comm, mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ hIH

end Exchange

/-! ### The main theorem -/

/-- For every parametrised word with affine exponents there is a multisum of a `q`-proper
function that gives the coefficient of the singular vector; by induction on the number of
inversions of the word, for all types of parameters at once. -/
theorem exists_isVev (hs : ¬ IsOfFinOrder s) (hC : C.IsFiniteType) (n : ℕ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (w : PWord I V), w.IsAff →
      invCount (w.map Prod.fst) = n →
        ∃ Φ : ((I ⊕ V) → ℤ) → K, IsQMultisum s Φ ∧ IsVev C s w Φ := by
  have hv := zpow_ne_one_of_not_isOfFinOrder hs
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ w hw hn
    rcases exists_adjacent_or_sorted w with ⟨w₁, x, y, w₂, rfl, hx, hy⟩ | ⟨w₁, w₂, rfl, h₁, h₂⟩
    · obtain ⟨bx, i, a⟩ := x
      obtain ⟨by', j, b⟩ := y
      simp only at hx hy
      subst hx hy
      have hw₁ : PWord.IsAff w₁ := fun l hl => hw l (List.mem_append_left _ hl)
      have ha : IsAff a := hw (true, i, a) (by simp)
      have hb : IsAff b := hw (false, j, b) (by simp)
      have hw₂ : PWord.IsAff w₂ := fun l hl => hw l (by simp [hl])
      have hinv : invCount (w₁.map Prod.fst ++ false :: true :: w₂.map Prod.fst) < n := by
        rw [← hn]
        simp only [List.map_append, List.map_cons]
        rw [invCount_append_true_false]
        omega
      by_cases hij : i = j
      · subst hij
        obtain ⟨e, he0, he⟩ := exists_pow_index_pow_d_eq C s hC i
        obtain ⟨Φ', hΦ', hvev⟩ := ih _ hinv (V ⊕ Unit) (PWord.commWord w₁ w₂ i a b)
          (PWord.commWord_isAff hw₁ hw₂ i ha hb)
          (congrArg invCount (PWord.map_fst_commWord w₁ w₂ i a b))
        exact ⟨_, isQMultisum_commVev C s hv hw₂ i ha hb he0 hΦ',
          IsVev.of_comm C s hv he0 he hvev⟩
      · have hw' : PWord.IsAff (w₁ ++ (false, j, b) :: (true, i, a) :: w₂) := by
          intro l hl
          rw [List.mem_append, List.mem_cons, List.mem_cons] at hl
          rcases hl with hl | rfl | rfl | hl
          · exact hw₁ l hl
          · exact hb
          · exact ha
          · exact hw₂ l hl
        obtain ⟨Φ, hΦ, hvev⟩ := ih _ hinv V (w₁ ++ (false, j, b) :: (true, i, a) :: w₂) hw'
          (by simp)
        exact ⟨Φ, hΦ, hvev.of_swap C s hij a b⟩
    · exact ⟨_, (isQProper_prod_kron s hv hw).isQMultisum, isVev_of_sorted C s hC h₁ h₂⟩

/-- **Normal ordering on a singular vector.**  Let `w` be a word in the divided powers
`E_i^(a)`, `F_i^(a)` of a quantum group of finite type, at a parameter that is not a root of
unity, whose exponents are affine forms in parameters `κ`.  There is a multisum `Φ` of a
`q`-proper function of a weight `λ` and of `κ` such that, in every module in matrix form and for
every singular vector `η` of weight `λ`, the vector `w(κ) η` is `Φ(λ, κ) η` plus a sum of
vectors of weights other than `λ`. -/
theorem exists_vev (hs : ¬ IsOfFinOrder s) (hC : C.IsFiniteType) {V : Type} [Fintype V]
    [DecidableEq V] (w : PWord I V) (hw : w.IsAff) :
    ∃ Φ : ((I ⊕ V) → ℤ) → K, IsQMultisum s Φ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (lam : I → ℤ)
        (η : ι → K), IsWeightVector C s ρ lam η → IsSingular C s ρ η → ∀ κ : V → ℤ,
          ∃ r ∈ ⨆ ν : {ν : I → ℤ // ν ≠ lam}, weightVectors C s ρ ν,
            (ρ (wordElt C s (w.eval κ))).mulVec η = Φ (Sum.elim lam κ) • η + r := by
  obtain ⟨Φ, hΦ, hvev⟩ := exists_isVev C s hs hC _ V w hw rfl
  refine ⟨Φ, hΦ, fun ρ lam η hwt hsing κ => ⟨_, hvev ρ lam η hwt hsing κ, ?_⟩⟩
  abel

end QuantumGroup

end
