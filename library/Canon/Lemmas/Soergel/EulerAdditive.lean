import Canon.Lemmas.Soergel.Coloured.Finite
import Canon.Lemmas.Soergel.DirectSum
import Canon.Lemmas.Soergel.EulerMarkov
import Canon.Lemmas.Soergel.TensorTwist
import Canon.Lemmas.Soergel.RightFreeTensor

/-!
# Additivity of the Euler characteristic of triply graded homology

Over a field call a complex bounded and free (`Soergel.BimoduleComplex.HasBoundedModel`) if it is
homotopy equivalent to one that is free on the right and has finite pieces bounded as in
`Soergel.BimoduleComplex.PieceBound`.  On these complexes the Euler characteristic `χ` of triply
graded homology

* is additive in twisted direct sums and finite direct sums;
* turns a shift by `(a, b)` into the factor `(-1)^b q^a`;
* does not depend on the order of the factors of a tensor product;
* satisfies `χ(P ⊗ B_s ⊗ X) = χ(P ⊗ F_s ⊗ X) + q⁻¹ χ(P ⊗ X)`, `F_s` the complex of a crossing.
-/

open LaurentPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex Module

variable {K : Type} [Field K] {n : ℕ}

/-- The complex is homotopy equivalent to one that is free on the right with bounded finite
pieces. -/
def BimoduleComplex.HasBoundedModel (M : BimoduleComplex K n) : Prop :=
  ∃ (X : BimoduleComplex K n) (c : ℤ), PieceBound X c ∧ X.RightFree ∧ HtpyEquiv M X

namespace BimoduleComplex.HasBoundedModel

variable {M N : BimoduleComplex K n}

/-- The property is invariant under homotopy equivalence. -/
theorem of_htpyEquiv (h : HasBoundedModel N) (e : HtpyEquiv M N) : HasBoundedModel M := by
  obtain ⟨X, c, hX, hX', e'⟩ := h
  exact ⟨X, c, hX, hX', e.trans e'⟩

/-- Tensor products keep the property. -/
theorem tensor (hM : HasBoundedModel M) (hN : HasBoundedModel N) :
    HasBoundedModel (M.tensor N) := by
  obtain ⟨X, c, hX, hX', e⟩ := hM
  obtain ⟨Y, d, hY, hY', e'⟩ := hN
  exact ⟨_, _, hX.tensor hY, hX'.tensor hY', e.tensor e'⟩

/-- Grading shifts keep the property. -/
theorem shift (hM : HasBoundedModel M) (a b : ℤ) : HasBoundedModel (M.shift a b) := by
  obtain ⟨X, c, hX, hX', e⟩ := hM
  exact ⟨_, _, hX.shift a b (c + |a| + |b|) (by have := le_abs_self a; have := neg_abs_le a
                                                have := abs_nonneg b; omega)
    (by have := le_abs_self b; have := abs_nonneg a; omega)
    (by have := neg_abs_le b; have := abs_nonneg a; omega), hX'.shift a b, e.shift a b⟩

/-- The Rouquier complex of a word has a bounded free model. -/
theorem rouquierEH (w : List (Fin (n - 1) × Bool)) : HasBoundedModel (rouquierEH K n w) := by
  refine ⟨_, _, pieceBound_rouquierModel w, ?_, rouquierEH_htpyEquiv_rouquierModel w⟩
  induction w with
  | nil => exact RightFree.regular
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    cases e
    · exact ih.Fm _ _
    · exact ih.Fp _ _

end BimoduleComplex.HasBoundedModel

/-- The bimodule `B_i` tensored with a complex is the model `Bfun`. -/
theorem htpyEquiv_soergel_tensor_Bfun {k : Type} [CommRing k] (i : Fin (n - 1))
    (X : BimoduleComplex k n) :
    HtpyEquiv ((soergel k n i).tensor X) (Bfun (lo n i) (hi n i) X) :=
  HtpyEquiv.symm ⟨HtpyData.ofEquiv' (soergelTensorEquiv i X) (soergelTensorEquiv_isBimodHom i X)
    (soergelTensorEquiv_d i X)⟩

/-- The model `Bfun` commutes with tensor products on the right. -/
theorem htpyEquiv_Bfun_tensor {k : Type} [CommRing k] (i : Fin (n - 1))
    (X Y : BimoduleComplex k n) :
    HtpyEquiv ((Bfun (lo n i) (hi n i) X).tensor Y) (Bfun (lo n i) (hi n i) (X.tensor Y)) :=
  (((htpyEquiv_soergel_tensor_Bfun i X).symm.tensor (HtpyEquiv.refl Y)).trans
    (HtpyEquiv.assoc _ _ _)).trans (htpyEquiv_soergel_tensor_Bfun i _)

/-- The model `Bfun` keeps bounded free models. -/
theorem BimoduleComplex.HasBoundedModel.Bfun {M : BimoduleComplex K n} (hM : HasBoundedModel M)
    (i : Fin (n - 1)) : HasBoundedModel (Bfun (lo n i) (hi n i) M) := by
  obtain ⟨X, c, hX, hX', e⟩ := hM
  exact ⟨_, _, hX.bfun _ _, hX'.Bfun _ _, ((htpyEquiv_soergel_tensor_Bfun i M).symm.trans
    ((HtpyEquiv.refl _).tensor e)).trans (htpyEquiv_soergel_tensor_Bfun i X)⟩

/-- A complex without pieces has Euler characteristic zero. -/
theorem eulerCharacteristic_eq_zero_of_piece {M : BimoduleComplex K n}
    (h : ∀ p b, M.piece p b = ⊥) (w : ℤ) : eulerCharacteristic M w = 0 := by
  apply HahnSeries.ext
  funext m
  rw [coeff_eulerCharacteristic M 0 w m fun p b _ => h p b,
    eulerCoeff_eq_sum_hochschildEuler M 0 w m
      (fun b => PieceBound.finite_of_eq_bot _ (h _ b)) (fun b _ => h _ b),
    HahnSeries.coeff_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : hochschildEuler M i (m - n) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun b => ?_
    have := subsingleton_hochschildHomology_of_piece M i (h (m - n) b)
    simp [finrank_zero_of_subsingleton]
  rw [h0, mul_zero, zero_smul]

/-- Additivity for a decomposition of the graded bimodule underlying a bounded complex. -/
theorem eulerCharacteristic_eq_add_of_grSum {X A B : BimoduleComplex K n}
    (S : GrSum X A B 0 0 0 0) {c : ℤ} (hX : PieceBound X c) (hA : PieceBound A c)
    (hB : PieceBound B c) (w : ℤ) :
    eulerCharacteristic X w = eulerCharacteristic A w + eulerCharacteristic B w := by
  apply HahnSeries.ext
  funext m
  rw [HahnSeries.coeff_add,
    coeff_eulerCharacteristic X c w m (fun p b hp => hX.eq_bot p b (Or.inl hp)),
    coeff_eulerCharacteristic A c w m (fun p b hp => hA.eq_bot p b (Or.inl hp)),
    coeff_eulerCharacteristic B c w m (fun p b hp => hB.eq_bot p b (Or.inl hp)),
    eulerCoeff_eq_sum_hochschildEuler X c w m (hX.finite _) (fun b hb => hX.eq_bot _ b (Or.inr hb)),
    eulerCoeff_eq_sum_hochschildEuler A c w m (hA.finite _) (fun b hb => hA.eq_bot _ b (Or.inr hb)),
    eulerCoeff_eq_sum_hochschildEuler B c w m (hB.finite _) (fun b hb => hB.eq_bot _ b (Or.inr hb)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul, ← mul_add]
  congr 2
  rw [hochschildEuler_eq_sum X i _ c fun b hb => hX.eq_bot _ b (Or.inr hb),
    hochschildEuler_eq_sum A i _ c fun b hb => hA.eq_bot _ b (Or.inr hb),
    hochschildEuler_eq_sum B i _ c fun b hb => hB.eq_bot _ b (Or.inr hb), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_add]
  congr 1
  have := finite_hochschildHomology A i (m - n + 0) (b + 0) (hA.finite _ _)
  have := finite_hochschildHomology B i (m - n + 0) (b + 0) (hB.finite _ _)
  have hdeg : ∀ (M : BimoduleComplex K n) {p q p' q' : ℤ}, p = p' → q = q' →
      finrank K (hochschildHomology M i p q) = finrank K (hochschildHomology M i p' q') := by
    rintro M _ _ _ _ rfl rfl
    rfl
  rw [(S.hochschildHomologyEquiv i (m - n) b).finrank_eq, Module.finrank_prod,
    hdeg A (add_zero _) (add_zero _), hdeg B (add_zero _) (add_zero _)]
  push_cast
  ring

/-- The Euler characteristic of a twisted direct sum of bounded free complexes. -/
theorem eulerCharacteristic_twist {M N : BimoduleComplex K n} (φ : TwistMap M N) {c : ℤ}
    (hM : PieceBound M c) (hN : PieceBound N c) (w : ℤ) :
    eulerCharacteristic (twist M N φ) w = eulerCharacteristic M w + eulerCharacteristic N w :=
  eulerCharacteristic_eq_add_of_grSum (GrSum.ofTwist φ) (hM.twist hN φ) hM hN w

/-- The Euler characteristic of a grading shift. -/
theorem eulerCharacteristic_shift {M : BimoduleComplex K n} {c : ℤ} (hM : PieceBound M c)
    (a b w : ℤ) :
    eulerCharacteristic (M.shift a b) w =
      HahnSeries.single a (((b.negOnePow : ℤ) : LaurentPolynomial ℤ)) *
        eulerCharacteristic M w := by
  let c' := c + |a| + |b|
  have ha := le_abs_self a
  have ha' := neg_abs_le a
  have hb := le_abs_self b
  have hb' := neg_abs_le b
  have hs := hM.shift a b c' (by omega) (by omega) (by omega)
  let S : GrSum (M.shift a b) M (zeroComplex K n) (-a) (-b) 0 0 :=
    { e :=
        { toFun := fun x => ((x : M.carrier), PUnit.unit)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun x => Prod.ext rfl rfl }
      xl := fun _ _ => rfl
      xr := fun _ _ => rfl
      mem := fun p q x => by
        rw [← sub_eq_add_neg, ← sub_eq_add_neg]
        exact ⟨fun h => ⟨h, Submodule.zero_mem _⟩, fun h => h.1⟩ }
  apply HahnSeries.ext
  funext m
  rw [HahnSeries.coeff_single_mul,
    coeff_eulerCharacteristic _ c' w m (fun p b hp => hs.eq_bot p b (Or.inl hp)),
    coeff_eulerCharacteristic M c w _ (fun p b hp => hM.eq_bot p b (Or.inl hp)),
    eulerCoeff_eq_sum_hochschildEuler _ c' w m (hs.finite _)
      (fun b hb => hs.eq_bot _ b (Or.inr hb)),
    eulerCoeff_eq_sum_hochschildEuler M c w _ (hM.finite _)
      (fun b hb => hM.eq_bot _ b (Or.inr hb)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : hochschildEuler (M.shift a b) i (m - n) =
      (b.negOnePow : ℤ) * hochschildEuler M i (m - a - n) := by
    unfold hochschildEuler
    rw [← finsum_comp_equiv (Equiv.addRight b), mul_finsum]
    refine finsum_congr fun e => ?_
    have := finite_hochschildHomology M i (m - (n : ℤ) + -a) (e + b + -b) (hM.finite _ _)
    have hz : Subsingleton (hochschildHomology (zeroComplex K n) i (m - (n : ℤ) + 0)
        (e + b + 0)) := subsingleton_hochschildHomology_of_piece _ i rfl
    simp only [Equiv.coe_addRight]
    have hrank : finrank K (hochschildHomology (M.shift a b) i (m - n) (e + b)) =
        finrank K (hochschildHomology M i (m - (n : ℤ) + -a) (e + b + -b)) :=
      (S.hochschildHomologyEquiv i (m - n) (e + b)).finrank_eq.trans
        (by rw [Module.finrank_prod,
          finrank_zero_of_subsingleton (M := hochschildHomology (zeroComplex K n) i _ _),
          add_zero])
    have hdeg : ∀ {p q p' q' : ℤ}, p = p' → q = q' →
        finrank K (hochschildHomology M i p q) = finrank K (hochschildHomology M i p' q') := by
      rintro _ _ _ _ rfl rfl
      rfl
    refine Eq.trans (congrArg (fun r : ℕ => ((e + b).negOnePow : ℤ) * (r : ℤ))
      (hrank.trans (hdeg (p' := m - a - n) (q' := e) (by ring) (by ring)))) ?_
    rw [Int.negOnePow_add]
    push_cast
    ring
  rw [key, mul_left_comm, mul_smul, zsmul_eq_mul]

namespace BimoduleComplex.HasBoundedModel

variable {M N : BimoduleComplex K n}

/-- The Euler characteristic of a grading shift. -/
theorem eulerCharacteristic_shift (hM : HasBoundedModel M) (a b w : ℤ) :
    eulerCharacteristic (M.shift a b) w =
      HahnSeries.single a (((b.negOnePow : ℤ) : LaurentPolynomial ℤ)) *
        eulerCharacteristic M w := by
  obtain ⟨X, c, hX, -, e⟩ := hM
  rw [eulerCharacteristic_eq_of_htpyEquiv (e.shift a b), eulerCharacteristic_eq_of_htpyEquiv e,
    Soergel.eulerCharacteristic_shift hX]

/-- **The trace property** of the Euler characteristic. -/
theorem eulerCharacteristic_tensor_comm (hM : HasBoundedModel M) (hN : HasBoundedModel N)
    (w : ℤ) : eulerCharacteristic (M.tensor N) w = eulerCharacteristic (N.tensor M) w := by
  obtain ⟨X, -, -, hX, e⟩ := hM
  obtain ⟨Y, -, -, hY, e'⟩ := hN
  rw [eulerCharacteristic_eq_of_htpyEquiv (e.tensor e'),
    eulerCharacteristic_eq_of_htpyEquiv (e'.tensor e)]
  exact eulerCharacteristic_congr _ _ w fun i p b => tripleHomology_tensor_comm X Y hX hY i p b

end BimoduleComplex.HasBoundedModel

/-- The Euler characteristic of a twisted direct sum tensored on the right. -/
theorem eulerCharacteristic_twist_tensor {A B Y : BimoduleComplex K n} (φ : TwistMap A B) {c : ℤ}
    (hA : PieceBound A c) (hB : PieceBound B c) (hY : Y.HasBoundedModel) (w : ℤ) :
    eulerCharacteristic ((twist A B φ).tensor Y) w =
      eulerCharacteristic (A.tensor Y) w + eulerCharacteristic (B.tensor Y) w := by
  obtain ⟨X, d, hX, -, e⟩ := hY
  rw [eulerCharacteristic_eq_of_htpyEquiv ((HtpyEquiv.refl _).tensor e),
    eulerCharacteristic_eq_of_htpyEquiv (HtpyEquiv.twist_tensor φ X),
    eulerCharacteristic_twist _ (hA.tensor hX) (hB.tensor hX),
    eulerCharacteristic_eq_of_htpyEquiv ((HtpyEquiv.refl A).tensor e),
    eulerCharacteristic_eq_of_htpyEquiv ((HtpyEquiv.refl B).tensor e)]

/-- The zero complex is bounded. -/
theorem pieceBound_zeroComplex (c : ℤ) : PieceBound (zeroComplex K n) c :=
  ⟨fun _ _ => PieceBound.finite_of_eq_bot _ rfl, fun _ _ _ => rfl⟩

/-- A finite direct sum of bounded complexes is bounded. -/
theorem pieceBound_sumOf {α : Type*} {c : ℤ} {M : α → BimoduleComplex K n}
    (hM : ∀ j, PieceBound (M j) c) : ∀ L : List α, PieceBound (sumOf L M) c
  | [] => pieceBound_zeroComplex c
  | j :: L => (hM j).twist (pieceBound_sumOf hM L) _

/-- The Euler characteristic of a finite direct sum tensored on the right. -/
theorem eulerCharacteristic_sumOf_tensor {α : Type*} {M : α → BimoduleComplex K n}
    {Y : BimoduleComplex K n} {c : ℤ} (hM : ∀ j, PieceBound (M j) c) (hY : Y.HasBoundedModel)
    (w : ℤ) : ∀ L : List α, eulerCharacteristic ((sumOf L M).tensor Y) w =
      (L.map fun j => eulerCharacteristic ((M j).tensor Y) w).sum
  | [] => by
    refine eulerCharacteristic_eq_zero_of_piece (fun p b => ?_) w
    refine Submodule.eq_bot_iff _ |>.2 fun t ht => ?_
    clear ht
    induction t using tensor_induction with
    | tmul m y => exact zero_tmul (zeroComplex K n) Y y
    | add x y hx hy => rw [hx, hy, add_zero]
  | j :: L => by
    rw [List.map_cons, List.sum_cons, ← eulerCharacteristic_sumOf_tensor hM hY w L]
    exact eulerCharacteristic_twist_tensor _ (hM j) (pieceBound_sumOf hM L) hY w

/-- **The crossing.** `χ(P ⊗ F_s ⊗ X) = χ(P ⊗ B_s ⊗ X) - q⁻¹ χ(P ⊗ X)`. -/
theorem eulerCharacteristic_positiveEH_tensor {P X : BimoduleComplex K n}
    (hP : P.HasBoundedModel) (hX : X.HasBoundedModel) (i : Fin (n - 1)) (w : ℤ) :
    eulerCharacteristic (P.tensor (Bfun (lo n i) (hi n i) X)) w =
      eulerCharacteristic (P.tensor ((positiveEH K n i).tensor X)) w +
        HahnSeries.single (-1 : ℤ) (1 : LaurentPolynomial ℤ) *
          eulerCharacteristic (P.tensor X) w := by
  obtain ⟨P', c, hP, hPf, eP⟩ := hP
  obtain ⟨X', d, hX, hXf, eX⟩ := hX
  have hB : HtpyEquiv (Bfun (lo n i) (hi n i) X) (Bfun (lo n i) (hi n i) X') :=
    ((htpyEquiv_soergel_tensor_Bfun i X).symm.trans ((HtpyEquiv.refl _).tensor eX)).trans
      (htpyEquiv_soergel_tensor_Bfun i X')
  have h1 : HtpyEquiv (P.tensor ((positiveEH K n i).tensor X))
      (P'.tensor (twist (Bfun (lo n i) (hi n i) X') (shift (-1) 1 X')
        (fpMap (lo n i) (hi n i) X'))) :=
    eP.tensor (((HtpyEquiv.refl _).tensor eX).trans (positiveEH_tensor K n i X'))
  have hbig : PieceBound (P'.tensor (X'.shift (-1) 1)) (c + (d + 1)) :=
    hP.tensor (hX.shift (-1) 1 (d + 1) (by omega) (by omega) (by omega))
  rw [eulerCharacteristic_eq_of_htpyEquiv (eP.tensor hB),
    eulerCharacteristic_eq_of_htpyEquiv (eP.tensor eX),
    eulerCharacteristic_eq_of_htpyEquiv (h1.trans (HtpyEquiv.tensor_twist _ _)),
    eulerCharacteristic_twist _ (hP.tensor (hX.bfun _ _)) hbig,
    eulerCharacteristic_eq_of_htpyEquiv (HtpyEquiv.tensorShift P' X' (-1) 1),
    eulerCharacteristic_shift (hP.tensor hX)]
  simp [add_assoc, ← add_mul]

end Soergel
