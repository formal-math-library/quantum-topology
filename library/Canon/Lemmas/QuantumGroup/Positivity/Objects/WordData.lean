/-
The multiplicities in words and in juxtapositions, as summand data.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Indecomposables
import Canon.Lemmas.QuantumGroup.Positivity.Operators.SingleVertex
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Norm

/-!
# Summand data of the words

Indecomposable pieces in every weight give the multiplicities of the words, symmetric under
`q ↦ q⁻¹`, the pairing counted by Lusztig's form, positive decompositions of juxtapositions and
the divided powers: summand data.

* `QuantumGroup.PositivityRoute.Indecomposables.wordClass`: the multiplicities in a word.
* `QuantumGroup.PositivityRoute.Indecomposables.juxtClass`: those in a juxtaposition.
* `QuantumGroup.PositivityRoute.Indecomposables.summandData`: the summand data.
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] {C : CartanDatum I}

/-- Pieces with the same object, shift and idempotent are equal. -/
theorem Piece.ext' {O A : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A} {P Q : Piece H}
    (h1 : P.obj = Q.obj) (h2 : P.shift = Q.shift) (h3 : P.idem = Q.idem) : P = Q := by
  cases P; cases Q; cases h1; cases h2; cases h3; rfl

namespace Indecomposables

variable {L : OperatorLaws C} (X : Indecomposables L)

/-- The multiplicities of the pieces in a word. -/
noncomputable def wordClass (w : List I) : X.Summands →₀ RatFunc ℚ :=
  X.pieceClass (L.wordPiece (⟨w, fun _ => rfl⟩ : Word fun i => w.count i))

/-- The multiplicities in a word of given weight. -/
theorem wordClass_eq {ν : I → ℕ} (v : Word ν) :
    X.wordClass v.1 = X.pieceClass (L.wordPiece v) := by
  obtain ⟨l, hl⟩ := v
  obtain rfl : ν = fun i => l.count i := funext fun i => (hl i).symm
  rfl

/-- The multiplicities in a word as a sum over its terms. -/
theorem wordClass_eq_sum {ν : I → ℕ} (v : Word ν) :
    X.wordClass v.1 = ∑ k, Finsupp.single (⟨ν, (X.decomp ν v).index k⟩ : X.Summands)
      ((RatFunc.X : RatFunc ℚ) ^ (X.decomp ν v).shift k) := by
  rw [wordClass_eq, X.pieceClass_eq_sum (X.decomp ν v)]

/-- The terms of a word are paired with terms of opposite shift. -/
theorem exists_neg_equiv {ν : I → ℕ} (v : Word ν) :
    ∃ σ : (X.decomp ν v).Index ≃ (X.decomp ν v).Index, ∀ k,
      (X.decomp ν v).index (σ k) = (X.decomp ν v).index k ∧
        (X.decomp ν v).shift (σ k) = -(X.decomp ν v).shift k := by
  classical
  set d := X.decomp ν v with hd
  have e : ∀ p : X.Index ν × ℤ,
      {k // (d.index k, d.shift k) = p} ≃ {k // (d.index k, -d.shift k) = p} := by
    intro p
    refine (Finite.card_eq.mp ?_).some
    simpa [Prod.ext_iff, neg_eq_iff_eq_neg, hd] using X.symm ν v p.1 p.2
  refine ⟨Equiv.ofFiberEquiv e, fun k => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp
    (Equiv.ofFiberEquiv_map (g := fun k => (d.index k, -d.shift k)) e k)
  exact ⟨h1, neg_eq_iff_eq_neg.mp h2⟩

/-- The multiplicities in a word are fixed by `q ↦ q⁻¹`. -/
theorem ratFuncBar_wordClass (w : List I) (a : X.Summands) :
    ratFuncBar (X.wordClass w a) = X.wordClass w a := by
  classical
  let v : Word fun i => w.count i := ⟨w, fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ := X.exists_neg_equiv v
  rw [show X.wordClass w = X.wordClass v.1 from rfl, X.wordClass_eq_sum v, Finsupp.finsetSum_apply,
    map_sum]
  refine Fintype.sum_equiv σ _ _ fun k => ?_
  rw [(hσ k).1, (hσ k).2, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · rw [ratFuncBar_X_zpow]
  · rw [map_zero]

/-- The homomorphisms between two words are the graded operators. -/
theorem finrank_wordPiece_corner {ν : I → ℕ} (u v : Word ν) (N : ℤ) :
    Module.finrank ℝ ((L.wordPiece u).toSummand.corner (L.wordPiece v).toSummand N) =
      Module.finrank ℝ (gradedOperators C ν u v N) := by
  refine LinearEquiv.finrank_eq
    { toFun := fun f => ⟨f.1 () (),
        GradedHoms.mem_of_eq (L.wordHoms ν) (Piece.mem_corner_iff.mp f.2).1 (by simp)⟩
      invFun := fun f => ⟨Piece.toMatrix f.1, Piece.toMatrix_mem_corner_iff.mpr
        ⟨GradedHoms.mem_of_eq (L.wordHoms ν) f.2 (by simp), one_mul _, mul_one _⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => Subtype.ext (Matrix.ext fun _ _ => rfl)
      right_inv := fun _ => rfl }

/-- Lusztig's form on two words pairs their multiplicities. -/
theorem bilinExtend_wordClass (w w' : List I) :
    bilinExtend (fun a b => HahnSeries.ofPowerSeries ℤ ℚ (X.pairing a b)) (X.wordClass w)
        (X.wordClass w') =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w')) := by
  classical
  let ν : I → ℕ := fun i => w.count i
  let u : Word ν := ⟨w, fun _ => rfl⟩
  by_cases h : ∀ i, w'.count i = ν i
  · let v : Word ν := ⟨w', h⟩
    refine HahnSeries.ext (funext fun N => ?_)
    rw [L.coeff_form ν u v N, ← finrank_wordPiece_corner (L := L),
      (X.decomp ν v).finrank_corner_to]
    rw [Finset.sum_congr rfl fun l _ => (X.decomp ν u).finrank_corner_from _ _]
    rw [show X.wordClass w = X.wordClass u.1 from rfl,
      show X.wordClass w' = X.wordClass v.1 from rfl,
      X.wordClass_eq_sum u, X.wordClass_eq_sum v]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, bilinExtend_single,
      HahnSeries.coeff_sum, pairing_mk]
    obtain ⟨σ, hσ⟩ := X.exists_neg_equiv u
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Fintype.sum_equiv σ _ _ fun k => ?_
    rw [(hσ k).1, (hσ k).2, ← zpow_add₀ RatFunc.X_ne_zero, coeff_pairingOn]
    rw [show N - (X.decomp ν v).shift l + -(X.decomp ν u).shift k =
      N - ((X.decomp ν u).shift k + (X.decomp ν v).shift l) by ring]
  · simp only [not_forall] at h
    obtain ⟨i, hi⟩ := h
    rw [form_word_eq_zero_of_count_ne C (u := w) (v := w') (i := i) (fun hh => hi hh.symm),
      map_zero]
    let v : Word fun i => w'.count i := ⟨w', fun _ => rfl⟩
    rw [show X.wordClass w = X.wordClass u.1 from rfl,
      show X.wordClass w' = X.wordClass v.1 from rfl,
      X.wordClass_eq_sum u, X.wordClass_eq_sum v]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, bilinExtend_single]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    rw [X.pairing_eq_zero fun hh => hi (congrFun hh i).symm, map_zero, smul_zero]

/-- The multiplicities in the juxtaposition of two indecomposable pieces. -/
noncomputable def juxtClass (a b : X.Summands) : X.Summands →₀ RatFunc ℚ :=
  X.pieceClass ((L.pairPiece (X.piece a.1 a.2) (X.piece b.1 b.2)).map _ L.pairHoms_le)

/-- Juxtaposition of words is juxtaposition of their terms. -/
theorem wordClass_append (w w' : List I) :
    X.wordClass (w ++ w') = bilinExtend X.juxtClass (X.wordClass w) (X.wordClass w') := by
  classical
  let u : Word fun i => w.count i := ⟨w, fun _ => rfl⟩
  let v : Word fun i => w'.count i := ⟨w', fun _ => rfl⟩
  have hQ : (L.pairPiece (L.wordPiece u) (L.wordPiece v)).map _ L.pairHoms_le =
      L.wordPiece (appendWord _ _ u v) := Piece.ext' rfl (add_zero 0) (juxt_one _ _)
  rw [show X.wordClass (w ++ w') = X.wordClass (appendWord _ _ u v).1 from rfl, X.wordClass_eq,
    ← hQ, X.pieceClass_eq_sum_smul (R := fun p : X.Index _ × X.Index _ =>
      (L.pairPiece (X.piece _ p.1) (X.piece _ p.2)).map _ L.pairHoms_le)
      ((L.pairDecomposition (X.decomp _ u) (X.decomp _ v)).map _ L.pairHoms_le),
    show X.wordClass w = X.wordClass u.1 from rfl, show X.wordClass w' = X.wordClass v.1 from rfl,
    X.wordClass_eq_sum u, X.wordClass_eq_sum v]
  simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, bilinExtend_single,
    zpow_add₀ (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0), Fintype.sum_prod_type, juxtClass]
  exact Finset.sum_comm

/-- Every indecomposable piece is a term of its word. -/
theorem exists_wordClass_ne_zero (a : X.Summands) : ∃ w, X.wordClass w a ≠ 0 := by
  classical
  obtain ⟨ν, i⟩ := a
  set Q := X.piece ν i with hQ
  set d := X.decomp ν Q.obj with hd
  have hterm : ∃ k, d.index k = i := by
    by_contra hno
    simp only [not_exists] at hno
    refine (X.basic ν).idem_ne_zero i ?_
    have hout : Piece.toMatrix Q.idem ∈ (L.wordPiece Q.obj).toSummand.corner Q.toSummand
        Q.shift ∧ Piece.toMatrix Q.idem ∈ Q.toSummand.corner (L.wordPiece Q.obj).toSummand
        (-Q.shift) :=
      ⟨Piece.toMatrix_mem_corner_iff.mpr ⟨GradedHoms.mem_of_eq _ Q.idem_mem (by simp),
        Q.idem_mul_idem, mul_one _⟩,
      Piece.toMatrix_mem_corner_iff.mpr ⟨GradedHoms.mem_of_eq _ Q.idem_mem (by simp),
        one_mul _, Q.idem_mul_idem⟩⟩
    have he : Piece.toMatrix Q.idem = ∑ k, (Piece.toMatrix Q.idem * d.incl k) *
        (d.proj k * Piece.toMatrix Q.idem) := by
      calc Piece.toMatrix Q.idem = Piece.toMatrix Q.idem * (L.wordPiece Q.obj).toSummand.idem *
            Piece.toMatrix Q.idem := by
            change _ = Piece.toMatrix Q.idem * Piece.toMatrix 1 * Piece.toMatrix Q.idem
            rw [Piece.toMatrix_mul, mul_one, Piece.toMatrix_mul, Q.idem_mul_idem]
        _ = _ := by
            rw [← d.sum_incl_mul_proj, Matrix.mul_sum, Matrix.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by simp only [Matrix.mul_assoc]
    refine he.trans (Finset.sum_eq_zero fun k _ => ?_)
    rcases lt_trichotomy (d.shift k + Q.shift) 0 with hk | hk | hk
    · rw [(X.basic ν).eq_zero_of_neg _ _ _ hk _ (Summand.mul_mem_corner (d.incl_mem k) hout.1),
        Matrix.zero_mul]
    · by_cases h0 : Piece.toMatrix Q.idem * d.incl k = 0
      · rw [h0, Matrix.zero_mul]
      · exact absurd ((X.basic ν).eq_of_ne_zero _ _ _ (Summand.mem_corner_of_eq
          (Summand.mul_mem_corner (d.incl_mem k) hout.1) hk) h0) (hno k)
    · rw [(X.basic ν).eq_zero_of_neg _ _ (-Q.shift + -d.shift k) (by omega) _
        (Summand.mul_mem_corner hout.2 (d.proj_mem k)), Matrix.mul_zero]
  obtain ⟨k₀, hk₀⟩ := hterm
  refine ⟨Q.obj.1, ?_⟩
  rw [X.wordClass_eq_sum Q.obj, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [← Finset.sum_filter]
  exact sum_X_zpow_ne_zero _ ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [show (X.decomp ν Q.obj).index k₀ = i from hk₀]⟩⟩ _

/-- A word with one letter is `[n]!` copies of one vector. -/
theorem exists_wordClass_replicate (i : I) (n : ℕ) :
    ∃ v : X.Summands →₀ RatFunc ℚ, (∀ a, v a ∈ natLaurent) ∧
      X.wordClass (List.replicate n i) =
        qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n • v := by
  classical
  let ν : I → ℕ := fun k => (List.replicate n i).count k
  let w : Word ν := ⟨List.replicate n i, fun _ => rfl⟩
  have hν : ∀ k, k ≠ i → ν k = 0 := fun k hk => by
    simp [ν, List.count_replicate, beq_iff_eq, Ne.symm hk]
  obtain ⟨ι, _, _, d, d₀, e, a, b, he, hee, ha, hb, hab, horth, hsum, hgen⟩ :=
    exists_singleVertex_splitting C hν w
  let R : Piece (L.wordHoms ν) := ⟨w, 0, e, he, hee⟩
  let D : Decomposition (fun _ : Unit => R.toSummand) (L.wordPiece w).toSummand :=
    { Index := ι
      index := fun _ => ()
      shift := fun j => 2 * ((d j : ℤ) - d₀)
      incl := fun j => Piece.toMatrix (a j)
      proj := fun j => Piece.toMatrix (b j)
      incl_mem := fun j => Piece.toMatrix_mem_corner_iff.mpr
        ⟨GradedHoms.mem_of_eq (L.wordHoms ν) (ha j) (by simp [R]), one_mul _, (hab j).1⟩
      proj_mem := fun j => Piece.toMatrix_mem_corner_iff.mpr
        ⟨GradedHoms.mem_of_eq (L.wordHoms ν) (hb j) (by simp [R]; ring), (hab j).2, mul_one _⟩
      proj_mul_incl_self := fun j => by rw [Piece.toMatrix_mul, horth, if_pos rfl]
      proj_mul_incl := fun j j' h => by
        rw [Piece.toMatrix_mul, horth, if_neg h]
        rfl
      sum_incl_mul_proj := Matrix.ext fun _ _ => by
        simp [Matrix.sum_apply, Piece.toMatrix_mul, hsum] }
  refine ⟨((RatFunc.X : RatFunc ℚ) ^ ((n.choose 2 : ℤ) - 2 * d₀)) • X.pieceClass R,
    fun x => by
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_mem (X_zpow_mem_natLaurent _) (X.pieceClass_mem R x), ?_⟩
  rw [show X.wordClass (List.replicate n i) = X.wordClass w.1 from rfl, X.wordClass_eq,
    X.pieceClass_eq_sum_smul (R := fun _ : Unit => R) D, ← Finset.sum_smul, smul_smul]
  congr 1
  have hd : C.d i = 1 := by
    have h := L.pairing_self i
    rw [CartanDatum.pairing, C.cartan_diag] at h
    omega
  have hνi : ν i = n := by simp [ν]
  have h := hgen (RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2)
  rw [hνi] at h
  have h := h.trans
    (prod_geom_sum_eq_qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) n)
  rw [hd, pow_one]
  rw [Units.val_mk0] at h
  calc ∑ j, (RatFunc.X : RatFunc ℚ) ^ (2 * ((d j : ℤ) - d₀))
      = (RatFunc.X : RatFunc ℚ) ^ (-2 * (d₀ : ℤ)) *
          ∑ j, ((RatFunc.X : RatFunc ℚ) ^ 2) ^ d j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]
        push_cast
        ring_nf
    _ = _ := by
        rw [h, ← mul_assoc, mul_comm (qFactorial _ n), ← zpow_natCast,
          ← zpow_add₀ RatFunc.X_ne_zero]
        ring_nf

/-- The summand data of the indecomposable pieces. -/
noncomputable def summandData : SummandData C X.Summands where
  mult := X.wordClass
  pairing := X.pairing
  product := X.juxtClass
  mult_mem _ := X.pieceClass_mem _
  bar_mult := X.ratFuncBar_wordClass
  exists_mult_ne_zero := X.exists_wordClass_ne_zero
  one_le_constantCoeff := by
    rintro ⟨ν, i⟩
    rw [pairing_mk, constantCoeff_pairingOn, Nat.one_le_cast]
    exact (X.basic ν).finrank_corner_self_pos i
  constantCoeff_eq_zero := by
    rintro ⟨ν, i⟩ ⟨ν', j⟩ h
    by_cases hν : ν = ν'
    · subst hν
      have h0 : (X.family ν i).corner (X.family ν j) 0 = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun f hf => by
          by_contra hne
          exact h (by rw [(X.basic ν).eq_of_ne_zero i j f hf hne])
      rw [pairing_mk, constantCoeff_pairingOn, h0, finrank_bot, Nat.cast_zero]
    · rw [X.pairing_eq_zero (by exact hν), map_zero]
  pairing_mult := X.bilinExtend_wordClass
  product_mem a b := X.pieceClass_mem _
  mult_append := X.wordClass_append
  exists_mult_replicate := X.exists_wordClass_replicate

end Indecomposables

end PositivityRoute

end QuantumGroup
