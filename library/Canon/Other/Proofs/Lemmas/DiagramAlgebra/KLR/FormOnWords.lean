import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.RestrictionAdjunction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SerreRelations
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleWords

/-!
# The form on plain words

When shuffle modules restrict the projectives of colour sequences, the form of `K₀(R)` satisfies
on plain words the recursion of the form of `f`: the restriction to one strand on the left is a
sum over the positions of that colour, with the powers of `q` of the skew derivation `e'_i`.

## Main statements

* `Canon.KLR.formAgreesOnWords`: the forms agree on plain words.
-/

noncomputable section

namespace Canon

open CategoryTheory

open scoped Classical in
/-- The class of a diagonal idempotent is the sum of the classes of its entries. -/
theorem GradedProjective.K0.of_diagonal {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} [SetLike.GradedMonoid 𝒜] (X : GradedProjective 𝒜) (d : X.index → A)
    (hd : X.idem = Matrix.diagonal d) (hmem : ∀ i, d i ∈ 𝒜 0) (hdd : ∀ i, d i * d i = d i) :
    GradedProjective.K0.of X =
      ∑ i, GradedProjective.K0.of (ofIdempotent (X.deg i) (d i) (hmem i) (hdd i)) := by
  let Y (i : X.index) := ofIdempotent (𝒜 := 𝒜) (X.deg i) (d i) (hmem i) (hdd i)
  let U (i : X.index) : X ⟶ Y i := homMk (Matrix.of fun p _ => if p = i then d i else 0)
    (fun p _ => by
      rcases eq_or_ne p i with rfl | h
      · show (if p = p then d p else 0) ∈ 𝒜 (X.deg p - X.deg p)
        rw [if_pos rfl, sub_self]
        exact hmem p
      · simp [h])
    (Matrix.ext fun p _ => by
      rw [hd, Matrix.diagonal_mul]
      rcases eq_or_ne p i with rfl | h
      · simp [hdd]
      · simp [h])
    (Matrix.ext fun p _ => by
      show ∑ _l : Unit, (if p = i then d i else 0) * d i = if p = i then d i else 0
      split_ifs <;> simp [hdd])
  let V (i : X.index) : Y i ⟶ X := homMk (Matrix.of fun _ q => if q = i then d i else 0)
    (fun _ q => by
      rcases eq_or_ne q i with rfl | h
      · show (if q = q then d q else 0) ∈ 𝒜 (X.deg q - X.deg q)
        rw [if_pos rfl, sub_self]
        exact hmem q
      · simp [h])
    (Matrix.ext fun _ q => by
      show ∑ _l : Unit, d i * (if q = i then d i else 0) = if q = i then d i else 0
      split_ifs <;> simp [hdd])
    (Matrix.ext fun _ q => by
      rw [hd, Matrix.mul_diagonal]
      rcases eq_or_ne q i with rfl | h
      · simp [hdd]
      · simp [h])
  refine SplitK0.of_eq_sum Finset.univ U V ?_
    (fun i _ => GradedProjective.hom_ext (Matrix.ext fun _ _ => ?_))
    fun i _ i' _ hne => GradedProjective.hom_ext (Matrix.ext fun _ _ => ?_)
  · refine GradedProjective.hom_ext (Matrix.ext fun p q => ?_)
    have hs : matrix (∑ r, U r ≫ V r) = ∑ r, matrix (U r ≫ V r) :=
      map_sum (AddMonoidHom.mk' (matrix (X := X) (Y := X)) matrix_add) _ _
    rw [hs, Matrix.sum_apply, matrix_id, hd, Matrix.diagonal_apply]
    refine (Finset.sum_eq_single p (fun r _ hr => ?_) (by simp)).trans ?_
    · show ∑ _l : Unit, (if p = r then d r else 0) * (if q = r then d r else 0) = 0
      simp [Ne.symm hr]
    · show ∑ _l : Unit, (if p = p then d p else 0) * (if q = p then d p else 0) = _
      rcases eq_or_ne p q with rfl | h
      · simp [hdd]
      · simp [h, Ne.symm h]
  · show ∑ l, (if l = i then d i else 0) * (if l = i then d i else 0) = d i
    simp [hdd]
  · show ∑ l, (if l = i then d i else 0) * (if l = i' then d i' else 0) = 0
    simp [hne.symm]

namespace KLR

open NegativeHalf TensorProduct CategoryTheory

open scoped RatFunc

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v}

section positions

open scoped Classical in
/-- The shuffles of `l` that move one strand of colour `i` to the left. -/
def positionShuffles (i : I) : List I → List (List Bool)
  | [] => []
  | j :: l => (if j = i then [true :: List.replicate l.length false] else []) ++
      (positionShuffles i l).map (false :: ·)

lemma leftPart_replicate (l : List I) : leftPart (List.replicate l.length false) l = [] := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [List.replicate_succ, leftPart, ih]

lemma rightPart_replicate (l : List I) : rightPart (List.replicate l.length false) l = l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [List.replicate_succ, rightPart, ih]

lemma shuffleDegree_replicate (l : List I) :
    shuffleDegree D (List.replicate l.length false) l = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [List.replicate_succ, shuffleDegree, ih, leftPart_replicate]

lemma eq_replicate_of_leftPart_eq_nil : ∀ {f : List Bool} {l : List I}, f.length = l.length →
    leftPart f l = [] → f = List.replicate l.length false
  | [], [], _, _ => rfl
  | true :: f, i :: l, _, h => by simp [leftPart] at h
  | false :: f, i :: l, hl, h => by
    rw [List.length_cons, List.replicate_succ,
      ← eq_replicate_of_leftPart_eq_nil (f := f) (l := l) (by simpa using hl)
        (by simpa [leftPart] using h)]

lemma mem_positionShuffles (i : I) : ∀ {l : List I} {f : List Bool},
    f ∈ positionShuffles i l ↔ f.length = l.length ∧ leftPart f l = [i]
  | [], f => by cases f <;> simp [positionShuffles, leftPart]
  | j :: l, [] => by
    rw [positionShuffles]
    split_ifs <;> simp
  | j :: l, true :: f => by
    classical
    rw [positionShuffles]
    constructor
    · intro h
      split_ifs at h with hj
      · obtain rfl : f = List.replicate l.length false := by simpa using h
        simp [leftPart, leftPart_replicate, hj]
      · simp at h
    · rintro ⟨h1, h2⟩
      obtain ⟨hj, h2⟩ : j = i ∧ leftPart f l = [] := by simpa [leftPart] using h2
      simp [hj, eq_replicate_of_leftPart_eq_nil (by simpa using h1) h2]
  | j :: l, false :: f => by
    classical
    rw [positionShuffles]
    simp only [List.length_cons, Nat.succ_inj, leftPart, ← mem_positionShuffles i]
    split_ifs <;> simp

lemma nodup_positionShuffles (i : I) (l : List I) : (positionShuffles i l).Nodup := by
  classical
  induction l with
  | nil => simp [positionShuffles]
  | cons j l ih =>
    rw [positionShuffles]
    refine List.nodup_append.2 ⟨by split_ifs <;> simp, ih.map fun a b h => (List.cons.inj h).2,
      fun a ha b hb => ?_⟩
    split_ifs at ha with hj
    · rw [List.mem_singleton] at ha
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
      rw [ha]
      simp
    · simp at ha

/-- The skew derivation of a word is the sum over the strands of its colour. -/
lemma skewDerivation_prod_theta (i : I) (l : List I) :
    skewDerivation i (l.map (theta (D := D))).prod =
      ((positionShuffles i l).map fun f =>
        ((qVar ^ shuffleDegree D f l : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          ((rightPart f l).map theta).prod).sum := by
  classical
  induction l with
  | nil => simp [positionShuffles]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, skewDerivation_mul, skewDerivation_theta, twist_theta,
      smul_mul_assoc, ih, positionShuffles, List.map_append, List.sum_append]
    congr 1
    · split_ifs with h
      · simp [shuffleDegree, rightPart, shuffleDegree_replicate, rightPart_replicate]
      · simp
    · rw [← List.sum_map_mul_left, List.smul_sum, List.map_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun f hf => ?_)
      obtain ⟨-, hf⟩ := (mem_positionShuffles i).1 hf
      simp only [Function.comp_apply, shuffleDegree, rightPart, hf, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.prod_cons, mul_smul_comm, smul_smul,
        sub_eq_add_neg, zpow_add, Units.val_mul, D.dot_comm i j]
      rw [mul_comm]

end positions

variable [Field k] (P : KLRParameters D k)

/-- The projective of a colour sequence. -/
abbrev seqProj {ν : I →₀ ℕ} (s : Seq ν) : Proj P ν :=
  GradedProjective.ofIdempotent 0 (e P s) (e_mem_degreePiece P s) (e_mul_self P s)

lemma toMultiset_injective : Function.Injective (Finsupp.toMultiset : (I →₀ ℕ) → Multiset I) := by
  classical
  exact fun a b h => by simpa using congrArg Multiset.toFinsupp h

lemma seqWeight_map_one {μ : I →₀ ℕ} (s : Seq μ) : seqWeight (s.1.map (·, 1)) = μ :=
  toMultiset_injective ((coe_eq_toMultiset_seqWeight s.1).symm.trans s.2)

lemma of_seqModule_plain {μ : I →₀ ℕ} (s : Seq μ) :
    K0.of P (seqModule P (s.1.map (·, 1))) = K0.of P (seqProj P s) :=
  K0.of_eq_of_presentation P (seqWeight_map_one s) _ _ (Equiv.refl Unit)
    (fun _ => by
      show (0 : ℤ) = -seqShift D (s.1.map (·, 1))
      rw [seqShift_map_one, neg_zero])
    fun _ _ => (seqIdempotent_map_one P s.1 _ s rfl).symm

lemma laurentExpansion_qVar (n : ℤ) :
    (((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) : LaurentSeries ℚ) = HahnSeries.single n 1 := by
  rw [← laurentExpansion_T, laurentExpansion, RingHom.comp_apply, integralLaurentHom_T]

/-- The coefficient of the form of two free modules. -/
lemma coeff_formRat_free {μ : I →₀ ℕ} (n : ℤ) :
    (formRat P (K0.of P (GradedProjective.free (𝒜 := degreePiece P μ) 0))
        (K0.of P (GradedProjective.free (𝒜 := degreePiece P μ) 0))).coeff n =
      (Module.finrank k (degreePiece P μ n) : ℚ) := by
  rw [formRat_apply, form_of, HahnSeries.map_coeff,
    GradedProjective.homRank_congr (degreePiece_bddBelow P)
      (GradedProjective.dualFreeIso (reflection P μ) (reflection_mem_degreePiece P) 0) (Iso.refl _),
    GradedProjective.coeff_homRank_free, neg_zero, zero_add, sub_zero]
  simp

lemma formRat_unit :
    formRat P (K0.of P (unitModule P)) (K0.of P (unitModule P)) = 1 := by
  ext n
  rw [show unitModule P = GradedProjective.free (𝒜 := degreePiece P (0 : I →₀ ℕ)) 0 from rfl,
    coeff_formRat_free, degreePiece_of_weight_zero P rfl, HahnSeries.coeff_one]
  rcases eq_or_ne n 0 with h | h
  · rw [if_pos h, if_pos h, finrank_top, ← LinearEquiv.finrank_eq
      (LinearEquiv.ofBijective (Algebra.linearMap k (KLRAlgebra P (0 : I →₀ ℕ)))
        (algebraMap_bijective_of_weight_zero P rfl)), Module.finrank_self]
    simp
  · rw [if_neg h, if_neg h, finrank_bot, Nat.cast_zero]

lemma formRat_strand (i : I) :
    formRat P (K0.of P (seqModule P [(i, 1)])) (K0.of P (seqModule P [(i, 1)])) =
      ((formWeight D i : RatFunc ℚ) : LaurentSeries ℚ) := by
  have hf : K0.of P (seqModule P [(i, 1)]) =
      K0.of P (GradedProjective.free (𝒜 := degreePiece P (Finsupp.single i 1)) 0) := by
    have := of_seqModule_plain P (Seq.const i 1)
    simp only [Seq.const, List.replicate_one] at this
    refine this.trans ?_
    refine K0.of_eq_of_presentation P rfl _ _ (Equiv.refl Unit) (fun _ => rfl) fun _ _ => ?_
    rw [weightCast_rfl]
    exact (e_const P).symm
  have hd : (0 : ℤ) < D.dot i i := by simp [D.d_pos i]
  set F := formRat P (K0.of P (seqModule P [(i, 1)])) (K0.of P (seqModule P [(i, 1)])) with hF
  have hc : ∀ n, F.coeff n = if 0 ≤ n ∧ D.dot i i ∣ n then 1 else 0 := fun n => by
    rw [hF, hf, coeff_formRat_free, finrank_degreePiece_oneStrand rfl P]
    split_ifs <;> simp
  have hmul : F * (1 - HahnSeries.single (D.dot i i) (1 : ℚ)) = 1 := by
    ext n
    rw [mul_sub, mul_one, HahnSeries.coeff_sub, hc, HahnSeries.coeff_one]
    conv_lhs => arg 2; rw [← sub_add_cancel n (D.dot i i)]
    rw [HahnSeries.coeff_mul_single_add, hc, mul_one]
    have hdvd : D.dot i i ∣ n - D.dot i i ↔ D.dot i i ∣ n := dvd_sub_self_right
    simp only [hdvd, sub_nonneg]
    generalize D.dot i i = δ at hd ⊢
    by_cases hn : δ ∣ n
    · obtain ⟨c, rfl⟩ := hn
      rcases lt_trichotomy c 0 with hc0 | rfl | hc0
      · have : δ * c < 0 := mul_neg_of_pos_of_neg hd hc0
        simp [this.not_ge, this.ne, (this.trans hd).not_ge]
      · simp [hd.not_ge]
      · have : δ ≤ δ * c := le_mul_of_one_le_right hd.le hc0
        simp [hd.le.trans this, this, (hd.trans_le this).ne']
    · have : n ≠ 0 := fun h => hn (h ▸ dvd_zero _)
      simp [hn, this]
  rw [formWeight, map_inv₀, map_sub, map_one, map_pow, ← zpow_natCast qVar (D.d i),
    laurentExpansion_qVar, HahnSeries.single_pow, one_pow,
    show (2 : ℕ) • (D.d i : ℤ) = D.dot i i by simp [two_mul]]
  exact eq_inv_of_mul_eq_one_left hmul

variable {P}
  (hsh : ∀ (ν ν' : I →₀ ℕ) (s : Seq (ν + ν')), IsRestriction (seqProj P s) (shuffleModule P 0 s))

open scoped Classical in
lemma tensorComponent_shuffles {ν ν' : I →₀ ℕ} (s : Seq (ν + ν')) :
    tensorComponent P ν ν' (∑ f : Shuffle ν ν' s,
        (LaurentPolynomial.T (shuffleDegree D f.1 s.1) : LaurentPolynomial ℤ) •
          (K0.of P (seqProj P f.leftSeq) ⊗ₜ[LaurentPolynomial ℤ] K0.of P (seqProj P f.rightSeq))) =
      GradedProjective.K0.of (shuffleModule P 0 s) := by
  rw [GradedProjective.K0.of_diagonal (shuffleModule P 0 s)
    (fun f : Shuffle ν ν' s => e P f.leftSeq ⊗ₜ e P f.rightSeq)
    (by
      show Matrix.diagonal _ = _
      congr 1
      exact Subsingleton.elim _ _) (fun f => by
      rw [← add_zero (0 : ℤ)]
      exact tmul_mem_tensorPiece (e_mem_degreePiece P _) (e_mem_degreePiece P _))
    (fun f => by rw [Algebra.TensorProduct.tmul_mul_tmul, e_mul_self, e_mul_self]), map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, tensorComponent, LinearMap.comp_apply, TensorProduct.map_tmul, K0.of, K0.of,
    DirectSum.component.lof_self, DirectSum.component.lof_self,
    GradedProjective.K0.tensorHom_tmul, GradedProjective.K0.T_smul_of]
  refine GradedProjective.K0.of_eq_of_iso (GradedProjective.isoOfEquiv
    (Equiv.punitProd PUnit) (fun _ => ?_) (Matrix.ext fun _ _ => rfl))
  show (0 : ℤ) + shuffleDegree D f.1 s.1 = 0 + 0 + shuffleDegree D f.1 s.1
  rw [add_zero]

include hsh in
open scoped Classical in
/-- The forms agree on plain words. -/
theorem formAgreesOnWords : FormAgreesOnWords P := by
  intro v
  induction v with
  | nil =>
    intro w
    rw [List.map_nil, of_seqModule_nil, List.map_nil, List.prod_nil, form_one_left]
    cases w with
    | nil => rw [List.map_nil, of_seqModule_nil, formRat_unit]; simp
    | cons j w =>
      rw [formRat_apply, form_of_ne]
      · simp [show (0 : LaurentSeries ℤ).map (Int.castRingHom ℚ) = 0 from map_zero ratCoefficients]
      · intro h
        have := congrArg (fun μ : I →₀ ℕ => μ j) h
        simp [seqWeight] at this
        omega
  | cons i v ih =>
    intro w
    have hLHS : K0.of P (seqModule P ((i :: v).map fun l => (l, 1))) =
        indProduct P (K0.of P (seqModule P [(i, 1)]))
          (K0.of P (seqModule P (v.map fun l => (l, 1)))) := by
      rw [← of_seqModule_append]
      rfl
    rw [hLHS, List.map_cons, List.prod_cons, form_theta_mul, map_mul,
      skewDerivation_prod_theta, map_list_sum, map_list_sum, List.map_map, List.map_map]
    by_cases hw : seqWeight (w.map fun l => (l, 1)) =
        seqWeight [(i, 1)] + seqWeight (v.map fun l => (l, 1))
    · let s : Seq (seqWeight [(i, 1)] + seqWeight (v.map fun l => (l, 1))) :=
        ⟨w, hw ▸ coe_eq_toMultiset_seqWeight w⟩
      rw [show K0.of P (seqModule P (w.map fun l => (l, 1))) = K0.of P (seqProj P s) from
        of_seqModule_plain P s, ← tensorPairing_eq_formRat (hsh _ _ s)
          (tensorComponent_shuffles s), map_sum, ← List.sum_map_mul_left]
      have hleft : ∀ f : Shuffle _ _ s, leftPart f.1 w = [i] := fun f =>
        List.perm_singleton.1 (Multiset.coe_eq_coe.1 (f.2.2.trans
          (coe_eq_toMultiset_seqWeight [i]).symm))
      have hterm : ∀ f : Shuffle _ _ s,
          tensorPairing P (K0.of P (seqModule P [(i, 1)]))
            (K0.of P (seqModule P (v.map fun l => (l, 1))))
            ((LaurentPolynomial.T (shuffleDegree D f.1 s.1) : LaurentPolynomial ℤ) •
              (K0.of P (seqProj P f.leftSeq) ⊗ₜ[LaurentPolynomial ℤ]
                K0.of P (seqProj P f.rightSeq))) =
          ((formWeight D i : RatFunc ℚ) : LaurentSeries ℚ) *
            ((((qVar ^ shuffleDegree D f.1 w : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
              NegativeHalf.form D (v.map theta).prod ((rightPart f.1 w).map theta).prod :
                RatFunc ℚ) : LaurentSeries ℚ) := fun f => by
        rw [TensorProduct.smul_tmul', tensorPairing_tmul, formRat_smul_right,
          ← of_seqModule_plain P f.leftSeq, ← of_seqModule_plain P f.rightSeq,
          show f.leftSeq.1 = [i] from hleft f, List.map_cons, List.map_nil, formRat_strand, ih,
          laurentExpansion_T, smul_eq_mul, map_mul, laurentExpansion_qVar,
          show f.rightSeq.1 = rightPart f.1 w from rfl]
        ring
      simp only [Finset.sum_congr rfl fun f _ => hterm f, Function.comp_apply, map_smul]
      rw [← List.sum_toFinset _ (nodup_positionShuffles i w)]
      refine (Finset.sum_map (Finset.univ (α := Shuffle _ _ s))
        ⟨fun f => f.1, fun _ _ h => Subtype.ext h⟩ (fun g : List Bool =>
        ((formWeight D i : RatFunc ℚ) : LaurentSeries ℚ) *
          ((((qVar ^ shuffleDegree D g w : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
            NegativeHalf.form D (v.map theta).prod ((rightPart g w).map theta).prod :
              RatFunc ℚ) : LaurentSeries ℚ))).symm.trans (Finset.sum_congr ?_ fun _ _ => rfl)
      ext g
      simp only [Finset.mem_map, Finset.mem_univ, true_and, List.mem_toFinset,
        mem_positionShuffles]
      refine ⟨?_, fun ⟨hg, hg'⟩ => ⟨⟨g, hg.trans s.length_eq, ?_⟩, rfl⟩⟩
      · rintro ⟨f, rfl⟩
        exact ⟨f.length_eq, hleft f⟩
      · show (leftPart g w : Multiset I) = _
        rw [hg']
        exact coe_eq_toMultiset_seqWeight [i]
    · rw [indProduct_of, formRat_apply, form_of_ne P (fun h => hw h.symm),
        show (0 : LaurentSeries ℤ).map (Int.castRingHom ℚ) = 0 from map_zero ratCoefficients,
        ← List.sum_map_mul_left, eq_comm]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hlen, hleft⟩ := (mem_positionShuffles i).1 hf
      have hne : seqWeight (v.map fun l => (l, 1)) ≠
          seqWeight ((rightPart f w).map fun l => (l, 1)) := fun h => hw (by
        refine toMultiset_injective ?_
        rw [map_add, h, ← coe_eq_toMultiset_seqWeight w,
          show seqWeight [(i, 1)] = seqWeight ([i].map fun l => (l, 1)) from rfl,
          ← coe_eq_toMultiset_seqWeight, ← coe_eq_toMultiset_seqWeight, Multiset.coe_add,
          ← hleft]
        exact (Multiset.coe_eq_coe.2 (perm_leftPart_append_rightPart hlen)).symm)
      simp only [Function.comp_apply, map_smul, smul_eq_mul, map_mul]
      rw [← ih, formRat_apply, form_of_ne P hne,
        show (0 : LaurentSeries ℤ).map (Int.castRingHom ℚ) = 0 from map_zero ratCoefficients,
        mul_zero, mul_zero]

end KLR

end Canon

end
