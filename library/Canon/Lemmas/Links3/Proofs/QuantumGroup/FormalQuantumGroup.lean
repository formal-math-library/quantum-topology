import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhUniversalRMatrix

/-!
# The quantum group over formal power series

`Canon.FormalQuantumGroup a d` is presented for any integer matrix `a` and units `d i`.  For the
Cartan matrix and the symmetrizers of a Cartan datum `C` it is the official quantum group
`QuantumGroup.UhB k C t` at `t = 1 / 2`, where `q = e^{ℏ / 2}`: the two algebras over `k⟦ℏ⟧` are
quotients of series over the free algebra on the same symbols by the closures of the same ideal.

## Main definitions and results

* `equiv`: the isomorphism of algebras; it takes `H_i`, `E_i`, `F_i` to `H_i`, `E_i`, `F_i`.
* `counit_equiv`: the counits.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (Pre preE preF preH preScalar preCartan preSerre relators cartanArg
  cartanSeries halfParameter)

variable {I : Type*} {k : Type*} [CommRing k]

/-! ### The symbols -/

variable (I k) in
/-- The symbols `H_i`, `E_i`, `F_i` in the order of the official free algebra. -/
def symbols : Free I k ≃ₐ[k] FreeAlgebra k (I ⊕ I ⊕ I) :=
  let e : I ⊕ I ⊕ I ≃ I ⊕ I ⊕ I := (Equiv.sumComm I (I ⊕ I)).trans (Equiv.sumAssoc I I I)
  AlgEquiv.ofAlgHom (FreeAlgebra.lift k (FreeAlgebra.ι k ∘ e))
    (FreeAlgebra.lift k (FreeAlgebra.ι k ∘ e.symm))
    (FreeAlgebra.hom_ext (funext fun x => by simp)) (FreeAlgebra.hom_ext (funext fun x => by simp))

@[simp]
theorem symbols_freeH (i : I) : symbols I k (freeH i) = FreeAlgebra.ι k (Sum.inr (Sum.inr i)) := by
  simp [symbols, freeH]

@[simp]
theorem symbols_freeE (i : I) : symbols I k (freeE i) = FreeAlgebra.ι k (Sum.inl i) := by
  simp [symbols, freeE]

@[simp]
theorem symbols_freeF (i : I) : symbols I k (freeF i) = FreeAlgebra.ι k (Sum.inr (Sum.inl i)) := by
  simp [symbols, freeF]

variable (I k) in
/-- Series over the free algebra, with the symbols in the official order. -/
def series : PowerSeries (Free I k) ≃+* Pre k I :=
  RingEquiv.ofRingHom (PowerSeries.map (symbols I k).toRingEquiv.toRingHom)
    (PowerSeries.map (symbols I k).symm.toRingEquiv.toRingHom)
    (RingHom.ext fun x => PowerSeries.ext fun n => by simp)
    (RingHom.ext fun x => PowerSeries.ext fun n => by simp)

theorem series_apply (u : PowerSeries (Free I k)) :
    series I k u = mapAlgHom (symbols I k).toAlgHom u :=
  rfl

@[simp]
theorem series_C (x : Free I k) : series I k (PowerSeries.C x) = PowerSeries.C (symbols I k x) := by
  simp [series_apply, mapAlgHom_apply]

@[simp]
theorem series_X : series I k X = X := by
  simp [series_apply, mapAlgHom_apply]

@[simp]
theorem series_scalarSeries (r : k⟦X⟧) : series I k (scalarSeries r) = preScalar k r := by
  rw [series_apply, mapAlgHom_scalarSeries]
  rfl

/-! ### The relations -/

variable [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}

/-- The scalar `d_i / 2` is the parameter of `q_i` and `K_i`. -/
theorem C_half (hd : ∀ i, (d i : k) = C.d i) (i : I) :
    PowerSeries.C (half d i) = C.d i • halfParameter k := by
  rw [half, hd, halfParameter, mul_comm, ← nsmul_eq_mul, map_nsmul]

/-- The parameters `q_i` agree. -/
theorem q_eq (hd : ∀ i, (d i : k) = C.d i) (i : I) :
    q d i = UhB.q k (halfParameter k) ^ C.d i := by
  refine Units.ext ?_
  rw [← UhB.q_nsmul_eq, ← C_half hd, UhB.q_val]
  change rescale (half d i) (exp k) = _
  rw [rescale_eq_subst, smul_eq_C_mul, mul_comm]

/-- The series `e^{X T c}` in the two notations. -/
theorem exp_subst_cartanArg (c : k) :
    (exp (Polynomial k)).subst (cartanArg k (PowerSeries.C c)) =
      expSeries (k := k) (c • (Polynomial.X : Polynomial k)) := by
  rw [cartanArg, map_C, mul_assoc, ← map_mul, mul_comm (PowerSeries.X), ← smul_eq_C_mul,
    ← rescale_eq_subst]
  ext n : 1
  rw [coeff_rescale, coeff_exp, expSeries, coeff_mk, one_div,
    IsScalarTower.algebraMap_apply ℚ k (Polynomial k), Polynomial.smul_eq_C_mul,
    Polynomial.smul_eq_C_mul, mul_comm Polynomial.X (Polynomial.C c), Polynomial.algebraMap_eq,
    mul_comm ((Polynomial.C c * Polynomial.X) ^ n)]

/-- The series `(K - K⁻¹) / (q_i - q_i⁻¹)` in the variable `T` agree. -/
theorem cartanSeries_eq (hd : ∀ i, (d i : k) = C.d i) (i : I) :
    cartanSeries k (C.d i • halfParameter k) =
      kRatio (k := k) d i (Polynomial.X : Polynomial k) := by
  refine qDiff_mul_left_cancel d i ?_
  rw [qDiff_mul_kRatio, qDiff, q_eq hd i, kSeries, kSeries, smul_neg, ← neg_smul,
    ← exp_subst_cartanArg, ← exp_subst_cartanArg, map_neg, C_half hd]
  have h := UhB.map_C_mul_cartanSeries (C.d i • halfParameter k)
  have e : -cartanArg k (C.d i • halfParameter k) = cartanArg k (-(C.d i • halfParameter k)) := by
    simp [cartanArg]
  rw [e] at h
  refine Eq.trans ?_ h
  rw [scalarSeries, ← UhB.q_nsmul_eq, UhB.q_val, UhB.q_inv_val]
  rfl

/-- The series `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` agree. -/
theorem series_kRatio (hd : ∀ i, (d i : k) = C.d i) (i : I) :
    series I k (kRatio (k := k) d i (freeH i)) =
      preCartan k i (cartanSeries k (C.d i • halfParameter k)) := by
  rw [series_apply, mapAlgHom_kRatio, cartanSeries_eq hd, preCartan]
  refine Eq.trans ?_ (mapAlgHom_kRatio d (Polynomial.aeval (R := k)
    (FreeAlgebra.ι k (Sum.inr (Sum.inr i) : I ⊕ I ⊕ I))) i Polynomial.X).symm
  rw [Polynomial.aeval_X]
  exact congrArg _ (symbols_freeH i)

/-- The quantum Serre elements agree. -/
theorem series_serre (hd : ∀ i, (d i : k) = C.d i) (i j : I) (x : I → Free I k) :
    series I k (serre d C.cartan (fun l => PowerSeries.C (x l)) i j) =
      preSerre k (halfParameter k) C i j (PowerSeries.C (symbols I k (x i)))
        (PowerSeries.C (symbols I k (x j))) := by
  simp only [serre, preSerre, map_sum, map_mul, map_pow, series_scalarSeries, series_C, q_eq hd,
    otherQBinom_eq, CartanDatum.serreExp]

/-- The relators of the two presentations are the same series. -/
theorem image_rel (hd : ∀ i, (d i : k) = C.d i) :
    series I k '' {u | Rel d C.cartan u} = relators k (halfParameter k) C := by
  classical
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    cases hu with
    | H_H i j =>
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, j, ?_⟩)))))
      simp [preH]
    | H_E i j =>
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, ?_⟩)))))
      simp [preH, preE, Int.cast_smul_eq_zsmul]
    | H_F i j =>
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, ?_⟩))))
      simp [preH, preF, Int.cast_smul_eq_zsmul]
    | E_F i j =>
      by_cases hij : i = j
      · subst hij
        refine Or.inl (Or.inl (Or.inl (Or.inr ⟨i, ?_⟩)))
        rw [if_pos rfl, map_sub, series_kRatio hd]
        simp [preE, preF]
      · refine Or.inl (Or.inl (Or.inr ⟨i, j, hij, ?_⟩))
        rw [if_neg hij]
        simp [preE, preF]
    | serre_E i j h =>
      refine Or.inl (Or.inr ⟨i, j, h, ?_⟩)
      rw [series_serre hd]
      simp [preE]
    | serre_F i j h =>
      refine Or.inr ⟨i, j, h, ?_⟩
      rw [series_serre hd]
      simp [preF]
  · rintro ((((((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩) |
      ⟨i, j, hij, rfl⟩) | ⟨i, j, hij, rfl⟩)
    · refine ⟨_, Rel.H_H i j, ?_⟩
      simp [preH]
    · refine ⟨_, Rel.H_E i j, ?_⟩
      simp [preH, preE, Int.cast_smul_eq_zsmul]
    · refine ⟨_, Rel.H_F i j, ?_⟩
      simp [preH, preF, Int.cast_smul_eq_zsmul]
    · refine ⟨_, Rel.E_F i i, ?_⟩
      rw [if_pos rfl, map_sub, series_kRatio hd]
      simp [preE, preF]
    · refine ⟨_, Rel.E_F i j, ?_⟩
      rw [if_neg hij]
      simp [preE, preF]
    · refine ⟨_, Rel.serre_E i j hij, ?_⟩
      rw [series_serre hd]
      simp [preE]
    · refine ⟨_, Rel.serre_F i j hij, ?_⟩
      rw [series_serre hd]
      simp [preF]

/-- An isomorphism of rings takes the ideal of a set to the ideal of its image. -/
theorem mem_span_image_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (s : Set R) (x : R) :
    e x ∈ TwoSidedIdeal.span (e '' s) ↔ x ∈ TwoSidedIdeal.span s := by
  constructor
  · intro h
    have hle : TwoSidedIdeal.span (e '' s) ≤ (TwoSidedIdeal.span s).comap e.symm :=
      TwoSidedIdeal.span_le.2 (by
        rintro _ ⟨y, hy, rfl⟩
        refine (TwoSidedIdeal.mem_comap _).2 ?_
        rw [RingEquiv.symm_apply_apply]
        exact TwoSidedIdeal.subset_span hy)
    have h' := (TwoSidedIdeal.mem_comap _).1 (hle h)
    rwa [RingEquiv.symm_apply_apply] at h'
  · intro h
    have hle : TwoSidedIdeal.span s ≤ (TwoSidedIdeal.span (e '' s)).comap e :=
      TwoSidedIdeal.span_le.2 fun y hy =>
        (TwoSidedIdeal.mem_comap _).2 (TwoSidedIdeal.subset_span ⟨y, hy, rfl⟩)
    exact (TwoSidedIdeal.mem_comap _).1 (hle h)

/-- The closures of the ideals of relations agree. -/
theorem mem_definingIdeal_iff (hd : ∀ i, (d i : k) = C.d i) (u : PowerSeries (Free I k)) :
    u ∈ definingIdeal C.toOther.a d ↔ series I k u ∈ UhB.ideal k (halfParameter k) C := by
  change u ∈ ⨅ N : ℕ, TwoSidedIdeal.span ({u | Rel d C.cartan u} ∪ {X ^ N}) ↔ _
  rw [UhB.ideal, TwoSidedIdeal.mem_iInf, TwoSidedIdeal.mem_iInf]
  refine forall_congr' fun N => ?_
  rw [← mem_span_image_iff (series I k), Set.image_union, image_rel hd, Set.image_singleton,
    map_pow, series_X]
  have h : ∀ A B : Set (Pre k I),
      TwoSidedIdeal.span (A ∪ B) = TwoSidedIdeal.span A ⊔ TwoSidedIdeal.span B := fun A B =>
    le_antisymm (TwoSidedIdeal.span_le.2 (Set.union_subset
      (fun x hx => TwoSidedIdeal.mem_sup_left (TwoSidedIdeal.subset_span hx))
      fun x hx => TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.subset_span hx)))
      (sup_le (TwoSidedIdeal.span_mono Set.subset_union_left)
        (TwoSidedIdeal.span_mono Set.subset_union_right))
  rw [h]

/-! ### The isomorphism -/

/-- **The quantum group over formal power series.**  For a Cartan datum the algebra is the official
quantum group at `q = e^{ℏ / 2}`. -/
def equiv (C : CartanDatum I) (d : I → kˣ) (hd : ∀ i, (d i : k) = C.d i) :
    Canon.FormalQuantumGroup C.toOther.a d ≃ₐ[k⟦X⟧] UhB k C (halfParameter k) :=
  AlgEquiv.ofRingEquiv
    (f := (RingCon.congr (c := (definingIdeal C.toOther.a d).ringCon)
      (d := (UhB.ideal k (halfParameter k) C).ringCon) (series I k) (by
        ext x y
        rw [RingCon.comap_rel, TwoSidedIdeal.rel_iff, TwoSidedIdeal.rel_iff, ← map_sub,
          mem_definingIdeal_iff hd]) :
        Canon.FormalQuantumGroup C.toOther.a d ≃+* UhB k C (halfParameter k)))
    fun r => congrArg (UhB.mk k C (halfParameter k)) (series_scalarSeries r)

/-- The class of a series goes to the class of the same series. -/
theorem equiv_mk (hd : ∀ i, (d i : k) = C.d i) (u : PowerSeries (Free I k)) :
    equiv C d hd (mk C.toOther.a d u) = UhB.mk k C (halfParameter k) (series I k u) :=
  rfl

@[simp]
theorem equiv_H (hd : ∀ i, (d i : k) = C.d i) (i : I) :
    equiv C d hd (H C.toOther.a d i) = UhB.H k C (halfParameter k) i :=
  (equiv_mk hd _).trans (congrArg _ (by simp [preH]))

@[simp]
theorem equiv_E (hd : ∀ i, (d i : k) = C.d i) (i : I) :
    equiv C d hd (E C.toOther.a d i) = UhB.E k C (halfParameter k) i :=
  (equiv_mk hd _).trans (congrArg _ (by simp [preE]))

@[simp]
theorem equiv_F (hd : ∀ i, (d i : k) = C.d i) (i : I) :
    equiv C d hd (F C.toOther.a d i) = UhB.F k C (halfParameter k) i :=
  (equiv_mk hd _).trans (congrArg _ (by simp [preF]))

/-- The class of `K_i = exp (ℏ d_i H_i / 2)` goes to `K_i`. -/
theorem equiv_kSeries (hd : ∀ i, (d i : k) = C.d i) (i : I) :
    equiv C d hd (mk C.toOther.a d (kSeries d i (freeH i))) = UhB.K k C (halfParameter k) i := by
  refine (equiv_mk hd _).trans (congrArg (UhB.mk k C (halfParameter k)) ?_)
  rw [series_apply, kSeries, mapAlgHom_expSeries_apply, map_smul, ← C_half hd,
    exp_subst_cartanArg]
  refine Eq.trans ?_ (mapAlgHom_expSeries_apply (Polynomial.aeval (R := k)
    (FreeAlgebra.ι k (Sum.inr (Sum.inr i) : I ⊕ I ⊕ I))) _).symm
  rw [map_smul, Polynomial.aeval_X]
  exact congrArg (fun x => expSeries (half d i • x)) (symbols_freeH i)

/-- **The counit.**  The official counit of the class of a series over the free algebra is the
series of the values of the counit on the symbols. -/
theorem counit_equiv (hd : ∀ i, (d i : k) = C.d i) (u : PowerSeries (Free I k)) :
    UhB.counit k C (halfParameter k) (equiv C d hd (mk C.toOther.a d u)) =
      PowerSeries.map (counit I k).toRingHom u := by
  refine DFunLike.congr_fun (f := ((UhB.counit k C (halfParameter k)).toRingHom.comp
      (UhB.mk k C (halfParameter k))).comp (series I k).toRingHom)
    (Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ ?_ ?_ fun a => ?_) u
  · simp [UhB.mk_X]
  · simp
  · induction a using FreeAlgebra.induction with
    | grade0 c =>
      have h : series I k (PowerSeries.C (algebraMap k (Free I k) c)) =
          preScalar k (PowerSeries.C c) := by
        rw [series_C, AlgEquiv.commutes, preScalar, PowerSeries.map_C]
      change UhB.counit k C (halfParameter k) (UhB.mk k C (halfParameter k) (series I k _)) = _
      rw [h]
      refine (AlgHom.commutes (UhB.counit k C (halfParameter k)) (PowerSeries.C c)).trans ?_
      simp
    | grade1 x =>
      rcases x with i | i | i
      · change UhB.counit k C (halfParameter k) (equiv C d hd (H C.toOther.a d i)) = _
        rw [equiv_H, UhB.counit_H]
        simp [counit]
      · change UhB.counit k C (halfParameter k) (equiv C d hd (E C.toOther.a d i)) = _
        rw [equiv_E, UhB.counit_E]
        simp [counit]
      · change UhB.counit k C (halfParameter k) (equiv C d hd (F C.toOther.a d i)) = _
        rw [equiv_F, UhB.counit_F]
        simp [counit]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

end Published3.Links.FormalQuantumGroup
