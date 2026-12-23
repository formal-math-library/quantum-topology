import Canon.Lemmas.Links3.Proofs.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.Reducibility.Casimir

/-!
# The canonical elements of the half of a quantum group in terms of words

The form `Canon.RootDatum.TriangularModel.Pos.pairing` of the proofs and the form
`QuantumGroup.Words.form` on the words in the simple roots agree up to a factor that depends on the
degree, over any field and at any parameter.  So the canonical elements `∑ y_b ⊗ x_b` of the proofs
are given by dual families of words.

## Main results

* `form_eq_wordScalar_mul`: the two forms.
* `canonicalSum_eq`: the canonical elements.
-/

noncomputable section

namespace Published3.Links.RootDatum

open _root_.QuantumGroup Canon.RootDatum.TriangularModel Finsupp

variable {I : Type*} [DecidableEq I] (D : Canon.CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- The skew derivation on words is the left skew derivation of the proofs. -/
private theorem eval_derL (i : I) (y : List I →₀ k) :
    Words.eval (theta D q) (Words.derL q (cartanDatum D) i y) =
      Pos.leftDeriv D q i (Words.eval (theta D q) y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w c =>
    rw [← mul_one c, ← smul_eq_mul, ← smul_single, map_smul, map_smul, map_smul, map_smul]
    congr 1
    induction w with
    | nil => simp [Words.derLWord]
    | cons j w ih =>
      rw [← Words.consL_single, Words.derL_consL, Words.eval_consL, Pos.leftDeriv_mul,
        Pos.leftDeriv_theta, Pos.twist_theta, map_add, map_smul, Words.eval_consL, ih,
        smul_mul_assoc, Canon.CartanDatum.form_single]
      congr 1
      · split_ifs <;> simp
      · rw [one_mul, one_mul]
        rfl

/-- The form on words, with a word in the first variable. -/
private theorem form_single_eq (w : List I) (y : List I →₀ k) :
    Words.form q (cartanDatum D) (single w 1) y =
      (w.map (Words.cst q (cartanDatum D))).prod *
        Pos.pairing D q (w.map (theta D q)).prod (Words.eval (theta D q) y) := by
  induction w generalizing y with
  | nil =>
    rw [Words.form_nil, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil,
      Pos.pairing_one_left]
    congr 1
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    | single w c => cases w <;> simp
  | cons i w ih =>
    rw [← Words.consL_single, Words.form_consL, ih, eval_derL, List.map_cons, List.map_cons,
      List.prod_cons, List.prod_cons, Pos.pairing_theta_mul, mul_assoc]

/-- The factor `∏ (q_i - q_i⁻¹) ^ (-n_i)` between the two forms in degree `∑ n_i α_i`. -/
def wordScalar (ν : Multiset I) : k := (ν.map (Words.cst q (cartanDatum D))).prod

/-- **The forms.** On words of degree `ν`, the form on words is the form of the proofs up to the
factor `wordScalar D q ν`. -/
theorem form_eq_wordScalar_mul {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ Words.wt k ν)
    (y : List I →₀ k) : Words.form q (cartanDatum D) x y =
      wordScalar D q ν * Pos.pairing D q (Words.eval (theta D q) x) (Words.eval (theta D q) y) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    dsimp only
    rw [form_single_eq, Words.eval_single, one_smul]
    rfl
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, mul_add]
  | smul c a _ ha =>
    simp only [map_smul, LinearMap.smul_apply, ha, smul_eq_mul]
    ring

/-- The letters of a word and its degree. -/
private theorem coe_eq_toMultiset_iff (w : List I) (ν : I →₀ ℕ) :
    (w : Multiset I) = Finsupp.toMultiset ν ↔ Pos.wordDegree w = rootSum ν := by
  have h : Finsupp.toMultiset (LusztigFree.weight w) = w := by
    induction w with
    | nil => rw [LusztigFree.weight_nil, map_zero]; rfl
    | cons i w ih =>
      rw [LusztigFree.weight_cons, map_add, ih, Finsupp.toMultiset_single, one_smul]
      rfl
  rw [wordDegree_eq_rootSum, rootSum_injective.eq_iff, ← h,
    (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp).eq_iff]

/-- The part of degree `ν` is spanned by the words of this degree. -/
private theorem map_wt (ν : I →₀ ℕ) : (Words.wt k (Finsupp.toMultiset ν)).map
    (Words.eval (theta D q)) = Pos.degreePart D q (rootSum ν) := by
  rw [Words.wt, Submodule.map_span, Pos.degreePart, Set.image_image]
  congr 1
  ext x
  simp only [Words.eval_single, one_smul, coe_eq_toMultiset_iff]
  rfl

variable {D q}

/-- The values of combinations of words of degree `ν`. -/
theorem eval_mem_degreePart {ν : I →₀ ℕ} {x : List I →₀ k}
    (hx : x ∈ Words.wt k (Finsupp.toMultiset ν)) :
    Words.eval (theta D q) x ∈ Pos.degreePart D q (rootSum ν) := map_wt D q ν ▸ ⟨x, hx, rfl⟩

/-- **The canonical elements** of the proofs are the ones of dual families of words, up to the
factor `wordScalar D q ν`. -/
theorem canonicalSum_eq (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {ν : I →₀ ℕ}
    (hν : Pos.IsNondegenerateAt D q (rootSum ν)) {n : ℕ} {b b' : Fin n → List I →₀ k}
    (h : Words.IsDualPair q (cartanDatum D) (Finsupp.toMultiset ν) b b') {N : Type*}
    [AddCommGroup N] [Module k N] (B : Pos D q →ₗ[k] Pos D q →ₗ[k] N) :
    Pos.canonicalSum D q (rootSum ν) B = wordScalar D q (Finsupp.toMultiset ν) •
      ∑ s, B (Words.eval (theta D q) (b s)) (Words.eval (theta D q) (b' s)) := by
  have hc : wordScalar D q (Finsupp.toMultiset ν) ≠ 0 :=
    Multiset.prod_ne_zero fun h0 => by
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h0
      exact Words.cst_ne_zero hq i hi
  -- the elements of the radical are zero in the half
  have hrad {x : List I →₀ k} (hx : x ∈ Words.wt k (Finsupp.toMultiset ν))
      (h0 : x ∈ Words.radical q (cartanDatum D)) : Words.eval (theta D q) x = 0 := by
    refine hν _ (eval_mem_degreePart hx) fun y hy => ?_
    rw [← map_wt] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    have h1 := form_eq_wordScalar_mul D q hy x
    rw [Words.form_symm, (Words.mem_radical q _).1 h0] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hc
  -- the expansion in the first family
  have hexp {p : Pos D q} (hp : p ∈ Pos.degreePart D q (rootSum ν)) :
      p = wordScalar D q (Finsupp.toMultiset ν) • ∑ s,
        Pos.pairing D q p (Words.eval (theta D q) (b' s)) • Words.eval (theta D q) (b s) := by
    rw [← map_wt] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    have h1 := hrad (sub_mem hx (sum_mem fun s _ => Submodule.smul_mem _ _ (h.mem s)))
      (h.expand x hx)
    rw [map_sub, sub_eq_zero, map_sum] at h1
    rw [Finset.smul_sum]
    refine h1.trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [map_smul, form_eq_wordScalar_mul D q hx, smul_smul]
  rw [Pos.canonicalSum, Finset.smul_sum]
  calc ∑ a, B (Pos.partBasis D q (rootSum ν) a : Pos D q) (Pos.dualVec D q (rootSum ν) a : Pos D q)
      = ∑ a, ∑ s, wordScalar D q (Finsupp.toMultiset ν) •
          Pos.pairing D q (Pos.partBasis D q (rootSum ν) a : Pos D q)
            (Words.eval (theta D q) (b' s)) •
          B (Words.eval (theta D q) (b s)) (Pos.dualVec D q (rootSum ν) a : Pos D q) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => rw [hexp (Pos.partBasis D q (rootSum ν) a).2]
        simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_rhs => rw [← Pos.sum_pairing_smul_dualVec hν (eval_mem_degreePart (h.mem' s)), map_sum,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul]

end Published3.Links.RootDatum
