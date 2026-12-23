import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AntipodeRMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.DecorateExamples

/-!
# The universal invariant of two clasped arches

For two arches that cross one another twice the series of the universal invariant is
`(S ⊗ id)` of the product of the two crossing elements, as in Habiro–Lê's formula
`c = (S ⊗ id) (R₂₁ R)` for the clasp. Truncations are compared degree by degree.

## Main definitions

* `Canon.BeadCalculus.Examples.doubleCrossing`: two arches crossing twice, with any crossings.

## Main statements

* `Canon.FormalQuantumGroup.universalInvariantSeries_doubleCrossing`: the value on them.
* `Canon.FormalQuantumGroup.universalInvariantSeries_cancelling`: opposite crossings cancel.
* `Canon.FormalQuantumGroup.coeff_one_universalInvariantSeries_mirror`: the mirror image of the
  clasp has the opposite linear term.
-/

open scoped TensorProduct

noncomputable section

namespace Canon

namespace BeadCalculus.Examples

open SlicedTangle

/-- Two arches that cross twice; the flags say whether the strand from the lower left is on top. -/
def doubleCrossing (o o' : Bool) : BottomTangleDiagram 2 :=
  ⟨⟨[⟨[((), false)], .crossing ((), true) ((), false) o, [((), true)]⟩,
      ⟨[((), false)], .crossing ((), false) ((), true) o', [((), true)]⟩,
      ⟨[], .cap ((), false), [((), false), ((), true)]⟩, ⟨[], .cap ((), false), []⟩],
    rfl, rfl, rfl, rfl, rfl⟩, by cases o <;> cases o' <;> decide,
    by cases o <;> cases o' <;> decide⟩

/-- The words of two arches that cross twice. -/
theorem decorate_doubleCrossing {R H : Type*} [CommRing R] [Ring H] [Algebra R H]
    (leg : Bool → H →ₗ[R] TensorAlgebra R H) (cr : Bool → H ⊗[R] H)
    (cup cap : TangleEnd Unit → TensorAlgebra R H) {ι : Type*} (S : Finset ι)
    (x y : Bool → ι → H) (h : ∀ o, cr o = ∑ e ∈ S, x o e ⊗ₜ y o e) (o o' : Bool) :
    BeadCalculus.decorate leg cr cup cap (doubleCrossing o o').diagram =
      ∑ a ∈ S, ∑ b ∈ S, PiTensorProduct.tprod R
        fun (i : Fin (doubleCrossing o o').diagram.strandTrace.numPieces) ↦
          if (i : ℕ) = 0 then cap ((), false) *
            (leg true (if o' then x o' b else y o' b) * leg true (if o then y o a else x o a))
          else leg false (if o then x o a else y o a) *
            (leg false (if o' then y o' b else x o' b) * cap ((), false)) := by
  refine (BeadCalculus.addWord_elementary leg cr cup cap (fun _ ↦ S) x y h _ _ _ _).trans ?_
  simp only [BeadCalculus.labelSum, doubleCrossing]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    congrArg _ (funext fun j ↦ ?_)
  cases o <;> cases o' <;>
  · have hj : j = ⟨0, Nat.succ_pos 1⟩ ∨ j = ⟨1, Nat.one_lt_two⟩ := by
      rcases j with ⟨j, hj⟩
      have : j < 2 := hj
      rcases j with _ | _ | j
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hj with rfl | rfl <;>
      simp (config := { decide := true }) [BeadCalculus.capWords, BeadCalculus.legWords,
        StrandTrace.addCap, StrandTrace.addCrossing, StrandTrace.initial,
        StrandTrace.numPieces, StrandTrace.top, StrandTrace.middle, StrandTrace.beside,
        StrandTrace.absorb, Function.update, mul_assoc]

end BeadCalculus.Examples

namespace FormalQuantumGroup

open PowerSeries MulOpposite BeadCalculus.Examples

section Truncation

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (d : I → kˣ)

omit [Algebra ℚ k] in
/-- Series in different legs of the square commute. -/
theorem commute_legSeries (u v : PowerSeries (Free I k)) :
    Commute (legSeries (k := k) (0 : Fin 2) u) (legSeries (k := k) 1 v) :=
  HAdic.commute_of_coeff fun i j ↦ by
    simpa [legSeries, mapAlgHom_apply] using commute_inLeg (I := I) (k := k) _ _

omit [Algebra ℚ k] in
/-- The exchange of the legs on a product of series in the legs. -/
theorem flip_legSeries (u v : PowerSeries (Free I k)) :
    HAdic.flip (legSeries (k := k) (0 : Fin 2) u * legSeries 1 v) =
      legSeries 0 v * legSeries 1 u := by
  unfold HAdic.flip
  rw [map_mul, HAdic.mapAlgHom_placeLegs_legSeries, HAdic.mapAlgHom_placeLegs_legSeries]
  exact (commute_legSeries v u).symm.eq

omit [Algebra ℚ k] in
/-- The exchange of the legs acts coefficient by coefficient. -/
theorem coeff_flip_congr {u v : PowerSeries (⨂[k] _ : Fin 2, Free I k)} {m : ℕ}
    (h : coeff m u = coeff m v) : coeff m (HAdic.flip u) = coeff m (HAdic.flip v) := by
  unfold HAdic.flip
  simp [mapAlgHom_apply, h]

/-- A tensor of polynomials as a series over the square. -/
def pairSeries :
    Polynomial (Free I k) ⊗[k] Polynomial (Free I k) →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  Algebra.TensorProduct.lift ((legSeries (0 : Fin 2)).comp (polySeries (Free I k)))
    ((legSeries (1 : Fin 2)).comp (polySeries (Free I k))) fun _ _ ↦ commute_legSeries _ _

omit [Algebra ℚ k] in
/-- The series of an elementary tensor. -/
theorem pairSeries_tmul (p q : Polynomial (Free I k)) :
    pairSeries (p ⊗ₜ q) = legSeries 0 (p : PowerSeries (Free I k)) * legSeries 1
      (q : PowerSeries (Free I k)) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

omit [Algebra ℚ k] in
/-- A truncation read as a series has the coefficients of the series below the bound. -/
theorem coeff_pairSeries_pairTrunc (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) {m N : ℕ}
    (hm : m < N) : coeff m (pairSeries (pairTrunc N u)) = coeff m u := by
  have key : ∀ l (z : ⨂[k] _ : Fin 2, Free I k), coeff m (pairSeries (TensorProduct.map
      ((Polynomial.monomial l).restrictScalars k) ((Polynomial.monomial 0).restrictScalars k)
      (pairFactors z))) = if m = l then z else 0 := by
    intro l z
    induction z using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, hx, hy]; split_ifs <;> simp
    | smul_tprod r f =>
      have hf : pairFactors (PiTensorProduct.tprod k f) = f 0 ⊗ₜ f 1 := by
        simp only [pairFactors, LinearMap.comp_apply, LinearEquiv.coe_coe]
        erw [PiTensorProduct.reindex_tprod, PiTensorProduct.tmulEquiv_symm_apply,
          TensorProduct.map_tmul]
        simp
        rfl
      rw [map_smul, map_smul, map_smul, show ∀ v : PowerSeries (⨂[k] _ : Fin 2, Free I k),
          coeff m (r • v) = r • coeff m v from fun _ ↦ rfl, hf, TensorProduct.map_tmul,
        pairSeries_tmul]
      simp only [LinearMap.restrictScalars_apply, Polynomial.coe_monomial, monomial_zero_eq_C,
        coeff_mul_C, legSeries, mapAlgHom_apply, map_C, coeff_map, RingHom.coe_coe,
        PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
        PiTensorProduct.tprod_mul_tprod]
      by_cases hml : m = l
      · subst hml
        rw [if_pos rfl, coeff_monomial_same]
        exact congrArg (fun g ↦ r • PiTensorProduct.tprod k g)
          (funext fun i ↦ by fin_cases i <;> simp)
      · rw [if_neg hml, coeff_monomial, if_neg hml, MultilinearMap.map_coord_zero _ 0 (by simp),
          smul_zero]
  rw [pairTrunc, map_sum, map_sum, Finset.sum_eq_single m (fun l _ hl ↦ by
    rw [key, if_neg hl.symm]) (by simp [hm]), key, if_pos rfl]

/-- The truncated antipode has the coefficients of the antipode below the bound. -/
theorem coeff_antipodeTrunc (p : Polynomial (Free I k)) {m N : ℕ} (hm : m < N) :
    coeff m (antipodeTrunc d N p : PowerSeries (Free I k)) =
      coeff m (antipodeSeries d (p : PowerSeries (Free I k))).unop := by
  simp [antipodeTrunc, antipodeSeries, polySeries, HAdic.coeff_unop_unopSeriesHom,
    Polynomial.coeff_monomial, hm]

omit [Algebra ℚ k] in
/-- A coefficient of a product only uses the coefficients up to its degree. -/
theorem coeff_mul_congr {A : Type*} [Ring A] {u u' v v' : PowerSeries A} {N : ℕ}
    (hu : ∀ m ≤ N, coeff m u = coeff m u') (hv : ∀ m ≤ N, coeff m v = coeff m v') :
    coeff N (u * v) = coeff N (u' * v') := by
  simp only [coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [hu _ (by omega), hv _ (by omega)]

/-- `S ⊗ id` as a linear map. -/
def antipodeFirstMap :
    PowerSeries (⨂[k] _ : Fin 2, Free I k) →ₗ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  HAdic.applyOpAt ((cubeLeft d (commute_inLeg (I := I) (k := k))).comp HAdic.leg13) 1

/-- The linear map is `antipodeFirst`. -/
theorem antipodeFirstMap_apply (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    antipodeFirstMap d u = antipodeFirst d u := rfl

/-- A coefficient of `(S ⊗ id) u` only uses the coefficients of `u` up to its degree. -/
theorem coeff_antipodeFirst_congr {u v : PowerSeries (⨂[k] _ : Fin 2, Free I k)} {N : ℕ}
    (h : ∀ m ≤ N, coeff m u = coeff m v) :
    coeff N (antipodeFirst d u) = coeff N (antipodeFirst d v) := by
  have hX : ∀ (n : ℕ) (w : PowerSeries (⨂[k] _ : Fin 2, Free I k)),
      antipodeFirstMap d (X ^ n * w) = X ^ n * antipodeFirstMap d w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro w
      rw [pow_succ', mul_assoc, mul_assoc, ← ih]
      simp only [antipodeFirstMap, HAdic.applyOpAt_apply, AlgHom.comp_apply]
      rw [map_mul, show HAdic.leg13 (X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) = X from
        mapAlgHom_X _, cubeLeft_X_mul]
  have e : u - v = X ^ (N + 1) * PowerSeries.mk fun m ↦ coeff (m + (N + 1)) (u - v) := by
    ext m : 1
    rw [coeff_X_pow_mul']
    split_ifs with hm
    · rw [coeff_mk, Nat.sub_add_cancel hm]
    · rw [map_sub, h m (by omega), sub_self]
  rw [← sub_eq_zero, ← map_sub, ← antipodeFirstMap_apply, ← antipodeFirstMap_apply, ← map_sub, e,
    hX, coeff_X_pow_mul', if_neg (by omega)]

/-- `(S ⊗ id) 1 = 1`. -/
theorem antipodeFirst_one : antipodeFirst d (1 : PowerSeries (⨂[k] _ : Fin 2, Free I k)) = 1 := by
  simp [antipodeFirst]

omit [Algebra ℚ k] in
/-- Products in the two legs multiply leg by leg. -/
theorem legSeries_mul_legSeries (u v u' v' : PowerSeries (Free I k)) :
    legSeries (k := k) (0 : Fin 2) u * legSeries 1 v * (legSeries 0 u' * legSeries 1 v') =
      legSeries 0 (u * u') * legSeries 1 (v * v') := by
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (legSeries (k := k) (1 : Fin 2) v),
    ← (commute_legSeries u' v).eq]
  simp only [mul_assoc]

end Truncation

section Invariant

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  (D : CartanDatum I) (d : I → kˣ) (w : List I) (h : IsStandardData D d w)

/-- The universal invariant of two arches that cross twice is `(S ⊗ id)` of the product of the
crossing elements; for the clasp it is `(S ⊗ id) (R₂₁ R)`. -/
theorem universalInvariantSeries_doubleCrossing (o o' : Bool) :
    universalInvariantSeries D d w h (doubleCrossing o o') = antipodeFirst d
      ((if o then HAdic.flip (rMatrixSeries D d w h) else rMatrixInvSeries D d w h) *
        if o' then rMatrixSeries D d w h else HAdic.flip (rMatrixInvSeries D d w h)) := by
  ext N : 1
  set R : Bool → PowerSeries (⨂[k] _ : Fin 2, Free I k) := fun b ↦
    if b then rMatrixSeries D d w h else rMatrixInvSeries D d w h
  obtain ⟨St, hSt⟩ := TensorProduct.exists_finset (crossingTrunc D d w h (N + 1) true)
  obtain ⟨Sf, hSf⟩ := TensorProduct.exists_finset (crossingTrunc D d w h (N + 1) false)
  set x : Bool → (Polynomial (Free I k) × Polynomial (Free I k)) ⊕
      (Polynomial (Free I k) × Polynomial (Free I k)) → Polynomial (Free I k) :=
    fun b ↦ Sum.elim (fun p ↦ if b then p.1 else 0) fun p ↦ if b then 0 else p.1
  set y : Bool → (Polynomial (Free I k) × Polynomial (Free I k)) ⊕
      (Polynomial (Free I k) × Polynomial (Free I k)) → Polynomial (Free I k) :=
    fun b ↦ Sum.elim (fun p ↦ p.2) fun p ↦ p.2
  have hxy : ∀ b, crossingTrunc D d w h (N + 1) b = ∑ e ∈ St.disjSum Sf, x b e ⊗ₜ y b e := by
    intro b
    cases b <;> simp [x, y, Finset.sum_disjSum, hSt, hSf]
  rw [universalInvariantSeries, coeff_mk,
    decorate_doubleCrossing _ _ _ _ (St.disjSum Sf) x y hxy]
  simp only [map_sum, LinearEquiv.coe_coe, PiTensorProduct.map_tprod]
  erw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    congrArg (fun z ↦ coeff N (powerMap (polySeries (Free I k)) 2 z))
      (PiTensorProduct.reindex_tprod _ _)]
  simp only [powerMap_tprod_two, Equiv.symm_symm, Equiv.ofBijective_apply]
  have h0 : (((doubleCrossing o o').diagram.strandTrace.bottom ⟨2 * ((0 : Fin 2) : ℕ) + 1,
      by cases o <;> cases o' <;> decide⟩ :
      Fin (doubleCrossing o o').diagram.strandTrace.numPieces) : ℕ) = 0 := by
    cases o <;> cases o' <;> rfl
  have h1 : (((doubleCrossing o o').diagram.strandTrace.bottom ⟨2 * ((1 : Fin 2) : ℕ) + 1,
      by cases o <;> cases o' <;> decide⟩ :
      Fin (doubleCrossing o o').diagram.strandTrace.numPieces) : ℕ) = 1 := by
    cases o <;> cases o' <;> rfl
  simp only [h0, h1, if_true, one_ne_zero, if_false]
  simp only [BeadCalculus.readFrom_zero, AlgHom.toLinearMap_apply, capTrunc, legTrunc,
    Bool.false_eq_true, if_true, if_false, LinearMap.comp_apply, map_mul, one_mul, mul_one,
    TensorAlgebra.lift_ι_apply, LinearMap.id_apply]
  have hpoly : ∀ p : Polynomial (Free I k), polySeries (k := k) (Free I k) p =
      (p : PowerSeries (Free I k)) := fun _ ↦ rfl
  simp only [hpoly]
  set P : _ → PowerSeries (Free I k) := fun a ↦ ↑(if o then y o a else x o a)
  set Q : _ → PowerSeries (Free I k) := fun a ↦ ↑(if o then x o a else y o a)
  set P' : _ → PowerSeries (Free I k) := fun b ↦ ↑(if o' then x o' b else y o' b)
  set Q' : _ → PowerSeries (Free I k) := fun b ↦ ↑(if o' then y o' b else x o' b)
  refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_).trans
    (b := ∑ a ∈ St.disjSum Sf, ∑ b ∈ St.disjSum Sf, coeff N (antipodeFirstMap d
      (legSeries 0 (P a) * legSeries 1 (Q a) * (legSeries 0 (P' b) * legSeries 1 (Q' b))))) ?_
  · rw [legSeries_mul_legSeries, antipodeFirstMap_apply, antipodeFirst_legs,
      map_mul (antipodeSeries d), unop_mul, map_mul (legSeries (k := k) (0 : Fin 2)),
      map_mul (legSeries (k := k) (1 : Fin 2))]
    refine coeff_mul_congr (fun m hm ↦ coeff_mul_congr ?_ ?_) fun _ _ ↦ rfl
    all_goals
      intro j hj
      simp only [legSeries, mapAlgHom_apply, coeff_map, P, P']
      rw [coeff_antipodeTrunc d _ (show j < N + 1 by omega)]
  · refine Eq.trans (b := coeff N (antipodeFirstMap d
      ((∑ a ∈ St.disjSum Sf, legSeries 0 (P a) * legSeries 1 (Q a)) *
        ∑ b ∈ St.disjSum Sf, legSeries 0 (P' b) * legSeries 1 (Q' b)))) ?_ ?_
    · rw [Finset.sum_mul_sum]
      simp only [map_sum]
    rw [antipodeFirstMap_apply]
    have hT : ∀ b, ∀ j ≤ N, coeff j (∑ e ∈ St.disjSum Sf,
        legSeries (k := k) (0 : Fin 2) (x b e : PowerSeries (Free I k)) *
          legSeries 1 (y b e : PowerSeries (Free I k))) = coeff j (R b) := fun b j hj ↦ by
      simp only [← pairSeries_tmul, ← map_sum (pairSeries (I := I) (k := k)), ← hxy]
      exact coeff_pairSeries_pairTrunc _ (Nat.lt_succ_of_le hj)
    have hF : ∀ b, ∀ j ≤ N, coeff j (∑ e ∈ St.disjSum Sf,
        legSeries (k := k) (0 : Fin 2) (y b e : PowerSeries (Free I k)) *
          legSeries 1 (x b e : PowerSeries (Free I k))) = coeff j (HAdic.flip (R b)) :=
        fun b j hj ↦ by
      rw [Finset.sum_congr rfl fun e _ ↦ (flip_legSeries (x b e : PowerSeries (Free I k))
        (y b e : PowerSeries (Free I k))).symm, ← map_sum]
      exact coeff_flip_congr (hT b j hj)
    have hP : ∀ j ≤ N, coeff j (∑ a ∈ St.disjSum Sf, legSeries 0 (P a) * legSeries 1 (Q a)) =
        coeff j (if o then HAdic.flip (R true) else R false) := by
      cases o
      · exact hT false
      · exact hF true
    have hQ : ∀ j ≤ N, coeff j (∑ b ∈ St.disjSum Sf, legSeries 0 (P' b) * legSeries 1 (Q' b)) =
        coeff j (if o' then R true else HAdic.flip (R false)) := by
      cases o'
      · exact hF false
      · exact hT true
    exact coeff_antipodeFirst_congr d fun m hm ↦
      coeff_mul_congr (fun j hj ↦ hP j (hj.trans hm)) fun j hj ↦ hQ j (hj.trans hm)

/-- The two crossing elements of the calculus are inverse to one another. -/
theorem rMatrixInvSeries_mul_rMatrixSeries :
    rMatrixInvSeries D d w h * rMatrixSeries D d w h = 1 ∧
      rMatrixSeries D d w h * rMatrixInvSeries D d w h = 1 := by
  have hD : cartanFactor (k := k) (gramMatrix D.a d)⁻¹ * cartanFactor (-(gramMatrix D.a d)⁻¹) = 1
      ∧ cartanFactor (k := k) (-(gramMatrix D.a d)⁻¹) * cartanFactor (gramMatrix D.a d)⁻¹ = 1 := by
    have e : (algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, (-(gramMatrix D.a d)⁻¹) i j • cartanPair i j :
        ⨂[k] _ : Fin 2, Free I k) =
        -(algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, (gramMatrix D.a d)⁻¹ i j • cartanPair i j) := by
      simp only [Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.neg_apply]
        module
    unfold cartanFactor
    rw [e]
    exact ⟨expSeries_mul_neg _, expSeries_neg_mul _⟩
  have hQ : constantCoeff (quasiRMatrix D.a d w) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, quasiRMatrix, coeff_mk]
    refine (Fintype.sum_eq_single (fun _ ↦ 0)
      fun n hn ↦ absurd (funext fun r ↦ Fin.fin_one_eq_zero (n r)) hn).trans ?_
    simp [quasiRTerm, invFactorial, qFactorial, scalarSeries]
  have h1 := PowerSeries.invOfUnit_mul (quasiRMatrix D.a d w) 1 (by simp [hQ])
  have h2 := PowerSeries.mul_invOfUnit (quasiRMatrix D.a d w) 1 (by simp [hQ])
  constructor
  · rw [rMatrixInvSeries, rMatrixSeries, mul_assoc, ← mul_assoc (cartanFactor (-_)), hD.2,
      one_mul, h2]
  · rw [rMatrixInvSeries, rMatrixSeries, mul_assoc, ← mul_assoc (PowerSeries.invOfUnit _ _), h1,
      one_mul, hD.1]

/-- Two crossings of opposite signs cancel: the value is that of two separate arches. -/
theorem universalInvariantSeries_cancelling (o : Bool) :
    universalInvariantSeries D d w h (doubleCrossing o !o) = 1 := by
  obtain ⟨e1, e2⟩ := rMatrixInvSeries_mul_rMatrixSeries D d w h
  rw [universalInvariantSeries_doubleCrossing]
  cases o
  · simp [e1, antipodeFirst_one]
  · simp [← map_mul, e2, antipodeFirst_one]

/-- The mirror image of the clasp has the opposite linear term, as the mirror homomorphism changes
the sign of `ℏ`. -/
theorem coeff_one_universalInvariantSeries_mirror :
    coeff 1 (universalInvariantSeries D d w h (doubleCrossing false false)) =
      -coeff 1 (universalInvariantSeries D d w h (doubleCrossing true true)) := by
  obtain ⟨e1, -⟩ := rMatrixInvSeries_mul_rMatrixSeries D d w h
  have hQ : coeff 0 (quasiRMatrix D.a d w) = 1 := by
    rw [quasiRMatrix, coeff_mk]
    refine (Fintype.sum_eq_single (fun _ ↦ 0)
      fun n hn ↦ absurd (funext fun r ↦ Fin.fin_one_eq_zero (n r)) hn).trans ?_
    simp [quasiRTerm, invFactorial, qFactorial, scalarSeries]
  have hRi : coeff 0 (rMatrixInvSeries D d w h) = 1 := by
    rw [rMatrixInvSeries, coeff_mul]
    simp [hQ, cartanFactor, expSeries]
  have hR : coeff 0 (rMatrixSeries D d w h) = 1 := by
    have := congrArg (coeff 0) e1
    simpa [coeff_mul, hRi] using this
  have h1 : coeff 1 (rMatrixInvSeries D d w h) = -coeff 1 (rMatrixSeries D d w h) := by
    have := congrArg (coeff 1) e1
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, hRi, hR] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [universalInvariantSeries_doubleCrossing, universalInvariantSeries_doubleCrossing,
    eq_neg_iff_add_eq_zero, ← map_add, ← antipodeFirstMap_apply, ← antipodeFirstMap_apply,
    ← map_add, antipodeFirstMap_apply]
  refine (coeff_antipodeFirst_congr (v := 1 + 1) d fun m hm ↦ ?_).trans ?_
  · unfold HAdic.flip
    interval_cases m <;>
      simp [-coeff_zero_eq_constantCoeff, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        mapAlgHom_apply, hR, hRi, h1]
  · rw [← antipodeFirstMap_apply, map_add, antipodeFirstMap_apply, antipodeFirst_one]
    simp

end Invariant

end FormalQuantumGroup

end Canon

end
