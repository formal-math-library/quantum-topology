/-
The torsion factor of an arbitrary space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.BasisChange
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.FrameChange

/-!
# Independence of the choices in a torsion factor

A splitting of a space of residual fields along a reduction to cohomological ones gives a
standard frame.  Every fibre integral of the exponential of the residual action, along this or
any other reduction to cohomological fields, is compared with it: the constants differ by the
square root of the Berezinian of the change of the classes, as do the torsion factors of the two
gauge fixings, so their quotient does not depend on the choices.

## Main results

* `QuantisationTheory.BVBFV.gaussianFactor_frame_eq`: the factors of two frames.
* `QuantisationTheory.BVBFV.fibreConstant_eq`: the constants of two fibre integrals.
* `QuantisationTheory.BVBFV.isTorsionFactor_unique`: the torsion factor is unique.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W : ResidualSpace P}

/-! ### The quadratic exponent of a fibre integral -/

/-- The Berezinian of the identity, for whichever decisions of equality. -/
theorem parityBerezinian_eq_one {T : Type} [Fintype T] {i : DecidableEq T} {i' : DecidableEq T}
    (d : T → ℤ) {G : Matrix T T ℝ} (hG : G = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one T ℝ i'
        _ _))) :
    @parityBerezinian T _ i d G = 1 := by
  obtain rfl := Subsingleton.elim i i'
  rw [hG, parityBerezinian, Matrix.submatrix_one _ Subtype.val_injective,
    Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one, Matrix.det_one, abs_one, div_one]

/-- The Berezinian of a frame is its parity Berezinian, for whichever decision of equality. -/
theorem parityBerezinian_eq_frameBerezinian {ρ ρ' : Type} [Fintype ρ'] {deg' : ρ' → ℕ} {m : ℕ}
    {i : DecidableEq ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m)} (de : Fin m → ℤ)
    (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
    (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ) (e f : Fin m → Bool × ι × ρ → ℝ) :
    @parityBerezinian _ _ i (Sum.elim (coordinateDegree deg') (Sum.elim de fun r => -1 - de r))
        (Matrix.of fun z z' => Sum.elim M (Sum.elim e f) z (σ z')) =
      frameBerezinian deg' de σ M e f := by
  classical
  have key : ∀ {T : Type} [Fintype T] (i i' : DecidableEq T) (A B : Matrix T T ℝ), A = B →
      @Matrix.det T i _ ℝ _ A = @Matrix.det T i' _ ℝ _ B := by
    rintro T _ i i' A B rfl
    rw [Subsingleton.elim i i']
  unfold parityBerezinian frameBerezinian
  exact congrArg₂ (fun a b : ℝ => |a| / |b|) (key _ _ _ _ rfl) (key _ _ _ _ rfl)

/-- An exponential on two vectors, without terms on fewer. -/
theorem exp_pair {G : GradedSpace.{0}} {F : List G.Point → StateRing}
    (h1 : ∀ a, F [a] = 0) (a b : G.Point) : exp F [a, b] = F [a, b] := by
  simp [exp, pow, mul, splits, BVBFV.one, Finset.sum_range_succ, h1]

/-- **The quadratic exponent of a fibre integral of the exponential of the residual action is the
action on the lines.** -/
theorem quadraticExponent_eq {ρ : Type} [Fintype ρ] {deg' : ρ → ℕ} {m : ℕ} {de : Fin m → ℤ}
    {e : Fin m → Bool × ι × W.Res → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}
    {M : Bool × ι × ρ → Bool × ι × W.Res → ℝ}
    {g : List ((compositeSpace n P.N ι ρ P.aPart deg').prod (lineSpace de)).Point → StateRing}
    (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    (hg : ∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0)
    (heq : comap (fibreMap n P.aPart W.deg deg' de e M) (exp W.residualAction) =
      mul (exp (seriesQuadratic de q _)) g) :
    q = Matrix.of fun r s => actionValue W (e r) (e s) := by
  have h1 : ∀ a, (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing) [a] = 0 :=
    fun a => residualAction_eq_zero W [a] (by simp)
  have hg0 : g [] = 1 := by
    have := congrFun heq []
    rw [comap_nil] at this
    simpa [exp, pow, BVBFV.one, mul, splits] using this.symm
  ext r s
  rw [Matrix.of_apply]
  have h := congrFun heq [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]
  rw [comap_pair] at h
  simp only [GradedMap.apply, fibreMap, List.map_map, Function.comp_def,
    Finset.sum_map_toList, exp_pair h1] at h
  replace h := (sum_residualAction _ _ (he r) (he s) 1 1).symm.trans h
  simp [mul, splits, exp, pow, BVBFV.one, Finset.sum_range_succ, hg0, seriesQuadratic] at h
  have hc := congrArg (PowerSeries.coeff 0) h
  have hg' := hg r s
  simp [actionCoeff_apply, constantCoefficient, hbarMonomial] at hc hg'
  simp only [hg', mul_zero, add_zero] at hc
  have hT : (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) ≠ 0 :=
    (LaurentPolynomial.isUnit_T (R := ℂ) (-1)).ne_zero
  refine Complex.ofReal_injective ((RingHom.injective LaurentPolynomial.C) ?_)
  simpa [hT, Complex.I_ne_zero] using hc.symm

/-! ### The standard frame of a splitting -/

section Standard

variable {W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

/-- The conjugate coordinate. -/
def flip {ρ : Type} (x : Bool × ι × ρ) : Bool × ι × ρ := (!x.1, x.2)

/-- The sign with which a coordinate pairs with its conjugate. -/
def flipSign (W' : ResidualSpace P) (x : Bool × ι × W'.Res) : ℝ :=
  pairingSign n (W'.deg x.2.2)

/-- A vector of one kind that the differential kills is killed by the action. -/
theorem actionValue_kills (k : Bool) (i : ι) {a : W.Res → ℝ}
    (ha : (bif k then differentialA W a else differentialB W a) = 0)
    (v : Bool × ι × W.Res → ℝ) :
    actionValue W (componentVector k i a) v = 0 ∧ actionValue W v (componentVector k i a) = 0 := by
  have h1 : ∀ z, ∑ r, a r * W.actionCoefficient (k, i, r) z = 0 := by
    rintro ⟨k', j, s⟩
    cases k <;> cases k' <;> simp only [ResidualSpace.actionCoefficient, mul_zero,
      Finset.sum_const_zero]
    · by_cases hij : i = j
      · simp only [if_pos hij, mul_left_comm (a _), ← Finset.mul_sum]
        have hs : ∑ r, a r * W.differential s r = 0 := by
          have := congrFun ha s
          rw [cond_false, differentialB_apply] at this
          simpa [mul_comm] using this
        rw [hs, mul_zero]
      · simp [hij]
    · by_cases hij : j = i
      · let p : ℤ := (W.deg s : ℤ) - 1
        have hs : ∑ r, a r * W.differential r s = 0 := by
          have := congrFun ha s
          rwa [cond_true, differentialA_apply] at this
        refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
          ((Finset.mul_sum Finset.univ (fun r => a r * W.differential r s)
            (koszulSign ℝ (1 - p) ((W.deg s : ℤ) - 2) *
              ((((1 - p) * ((n : ℤ) + 1 - p)).negOnePow : ℤ) : ℝ))).symm.trans
            (by rw [hs, mul_zero]))
        rw [if_pos hij]
        by_cases hd : W.differential r s = 0
        · simp [hd]
        · have : W.deg s = W.deg r + 1 := by_contra fun h => hd (W.differential_eq_zero r s h)
          rw [show p = (W.deg r : ℤ) by simp [p, this]]
          ring
      · simp [hij]
  have h2 : ∀ z, ∑ r, a r * W.actionCoefficient z (k, i, r) = 0 := fun z => by
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
      ((Finset.mul_sum Finset.univ (fun r => a r * W.actionCoefficient (k, i, r) z)
        (koszulSign ℝ (coordinateDegree W.deg z) (-coordinateDegree W.deg z))).symm.trans
        (by rw [h1, mul_zero]))
    by_cases hd : coordinateDegree W.deg z + coordinateDegree W.deg (k, i, r) = 0
    · rw [actionCoefficient_symm W z, show coordinateDegree W.deg (k, i, r) =
        -coordinateDegree W.deg z by omega]
      ring
    · rw [actionCoefficient_eq_zero W z _ hd, actionCoefficient_eq_zero W _ z (by omega)]
      ring
  constructor
  · simp only [actionValue, mul_assoc, ← Finset.mul_sum]
    rw [sum_componentVector_mul]
    simp only [Finset.mul_sum, mul_left_comm (a _)]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun z _ => by rw [← Finset.mul_sum, h1, mul_zero]
  · refine Finset.sum_eq_zero fun y _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_componentVector_mul, h2, mul_zero]

variable (hM : IsResidualReduction W W' M) (hW' : ∀ a b, W'.differential a b = 0)
  (S : Splitting W W' M)

include hM hW'

/-- The images of the coordinates are cycles. -/
theorem differential_image (k : Bool) (t : W'.Res) :
    (bif k then differentialA W (M k t) else differentialB W (M k t)) = 0 := by
  cases k
  · funext r
    rw [cond_false, differentialB_apply]
    exact (Finset.sum_congr rfl fun s _ => mul_comm _ _).trans
      ((hM.2.2.2.1 t r).trans (Finset.sum_eq_zero fun _ _ => by rw [hW', zero_mul]))
  · funext s
    rw [cond_true, differentialA_apply]
    exact (hM.2.2.1 t s).trans (Finset.sum_eq_zero fun _ _ => by rw [hW', zero_mul])

/-- The conjugates of the lines are killed by the differentials. -/
theorem differential_dual (u : S.Index) :
    differentialA W (S.basis (Sum.inr (Sum.inr u))) = 0 ∧
      differentialB W (S.dual (Sum.inr (Sum.inl u))) = 0 := by
  refine ⟨by rw [← S.differential_basis, differentialA_differentialA], funext fun r => ?_⟩
  have h : (S.basis.coord (Sum.inr (Sum.inl u))).comp (differentialA W) = 0 :=
    S.basis.ext fun g => by
      rw [LinearMap.comp_apply, LinearMap.zero_apply]
      rcases g with t | v | v
      · rw [S.basis_inl, show differentialA W (M true t) = 0 from differential_image hM hW' true t,
          map_zero]
      · rw [S.differential_basis, Basis.coord_apply, Basis.repr_self]
        simp
      · rw [← S.differential_basis, differentialA_differentialA, map_zero]
  have hsum : differentialA W (Pi.single r 1) = ∑ s, W.differential r s • Pi.single s (1 : ℝ) := by
    funext s
    simp [differentialA_apply, Pi.single_apply, Finset.sum_apply, Finset.sum_ite_eq']
  have := LinearMap.congr_fun h (Pi.single r 1)
  rw [LinearMap.comp_apply, hsum, map_sum] at this
  rw [differentialB_apply]
  simpa [Splitting.dual] using this

variable (ι)

/-- **A splitting gives a standard frame.** -/
theorem isStandardFrame {m : ℕ} (η : Fin m ≃ Bool × ι × S.Index) :
    IsStandardFrame W (coordinateDegree W'.deg) (fun r => S.lineDegree (η r))
      (componentMatrix ι M) (fun r => S.line (η r)) (fun r => S.conjugate (η r)) flip
      (flipSign W') := by
  have hhe : ∀ (l : Bool × ι × S.Index) y,
      coordinateDegree W.deg y ≠ S.lineDegree l → S.line l y = 0 := by
    rintro ⟨_ | _, i, u⟩ y hy
    · refine componentVector_eq_zero false i (S.isHomogeneous_dual hM _) y ?_
      simpa [Splitting.lineDegree, Splitting.basisDegree,
        show (S.degree u : ℤ) + 1 - 2 = (S.degree u : ℤ) - 1 by ring] using hy
    · exact componentVector_eq_zero true i (S.homogeneous u) y (by
        simpa [Splitting.lineDegree] using hy)
  have hhf : ∀ (l : Bool × ι × S.Index) y,
      coordinateDegree W.deg y ≠ -1 - S.lineDegree l → S.conjugate l y = 0 := by
    rintro ⟨_ | _, i, u⟩ y hy
    · simp only [Splitting.conjugate]
      rw [Pi.smul_apply, componentVector_eq_zero true i
        (S.isHomogeneous_basis hM _) y ?_, smul_zero]
      simpa [Splitting.lineDegree, Splitting.basisDegree,
        show -1 - ((S.degree u : ℤ) - 1) = 1 - ((S.degree u : ℤ) + 1) by ring] using hy
    · simp only [Splitting.conjugate]
      rw [Pi.smul_apply, componentVector_eq_zero false i
        (S.isHomogeneous_dual hM _) y ?_, smul_zero]
      simpa [Splitting.lineDegree, Splitting.basisDegree,
        show -1 - (1 - (S.degree u : ℤ)) = (S.degree u : ℤ) - 2 by ring] using hy
  -- all rows are multiples of the vectors of the splitting, indexed by `Bool × ι × G`
  let G := W'.Res ⊕ S.Index ⊕ S.Index
  let vec : Bool × ι × G → Bool × ι × W.Res → ℝ := fun a =>
    componentVector a.1 a.2.1 (bif a.1 then S.basis a.2.2 else S.dual a.2.2)
  have hvec : ∀ a b, coordinatePairing n W.deg (vec a) (vec b) =
      if b = flip a then pairingSign n (S.basisDegree a.2.2) else 0 := by
    rintro ⟨k, i, g⟩ ⟨k', j, g'⟩
    rw [coordinatePairing_componentVector]
    rcases k with _ | _ <;> rcases k' with _ | _
    · simp [flip]
    · simp only [cond_true, cond_false]
      rw [sum_pairingSign_mul (S.isHomogeneous_dual hM g), S.sum_dual_mul_basis]
      by_cases hij : i = j <;> by_cases hg : g = g' <;> simp [flip, hij, hg, eq_comm]
    · simp only [cond_true, cond_false]
      rw [sum_pairingSign_mul (S.isHomogeneous_basis hM g), S.sum_basis_mul_dual]
      by_cases hij : i = j <;> by_cases hg : g = g' <;> simp [flip, hij, hg, eq_comm]
    · simp [flip]
  let li : Bool × ι × S.Index → Bool × ι × G := fun l =>
    (l.1, l.2.1, bif l.1 then Sum.inr (Sum.inl l.2.2) else Sum.inr (Sum.inr l.2.2))
  let im : Bool × ι × W'.Res → Bool × ι × G := fun x => (x.1, x.2.1, Sum.inl x.2.2)
  have hrow : ∀ x, componentMatrix ι M x = vec (im x) := by
    rintro ⟨_ | _, i, t⟩ <;> rw [componentMatrix_eq] <;> refine congrArg _ ?_
    · exact funext fun r => (S.coord_inl t r).symm
    · exact (S.basis_inl t).symm
  have hline : ∀ l, S.line l = vec (li l) := by rintro ⟨_ | _, i, u⟩ <;> rfl
  let sc : Bool × ι × S.Index → ℝ := fun l => pairingSign n (S.basisDegree (li l).2.2)
  have hconj : ∀ l, S.conjugate l = sc l • vec (flip (li l)) := by
    rintro ⟨_ | _, i, u⟩ <;> rfl
  have hflip : ∀ a : Bool × ι × G, flip (flip a) = a := fun a => by simp [flip]
  have hsmul : ∀ (a : ℝ) (v w : Bool × ι × W.Res → ℝ),
      coordinatePairing n W.deg (a • v) w = a * coordinatePairing n W.deg v w ∧
        coordinatePairing n W.deg v (a • w) = a * coordinatePairing n W.deg v w := fun a v w =>
    ⟨LinearMap.congr_fun ((pairingForm W.deg n).map_smul a v) w,
      (pairingForm W.deg n v).map_smul a w⟩
  have hli : Function.Injective li := by
    rintro ⟨k, i, u⟩ ⟨k', j, v⟩ h
    simp only [li, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    cases k
    · exact congrArg _ (congrArg _ (Sum.inr_injective (Sum.inr_injective h)))
    · exact congrArg _ (congrArg _ (Sum.inl_injective (Sum.inr_injective h)))
  have hne₁ : ∀ l x, im x ≠ flip (li l) ∧ im x ≠ li l := by
    rintro ⟨_ | _, i, u⟩ ⟨k, j, t⟩ <;> simp [li, im, flip]
  have hne₂ : ∀ l l', li l' ≠ flip (li l) := by
    rintro ⟨_ | _, i, u⟩ ⟨_ | _, j, v⟩ <;> simp [li, flip]
    exacts [fun _ h => Sum.inl_ne_inr (Sum.inr_injective h),
      fun _ h => Sum.inr_ne_inl (Sum.inr_injective h)]
  have hone : ∀ g, pairingSign n (S.basisDegree g) ≠ 0 := fun g =>
    left_ne_zero_of_mul ((pairingSign_mul_self n _).trans_ne one_ne_zero)
  refine
    { degree_image := fun x y hy => ?_
      degree_line := fun r => hhe (η r)
      degree_conjugate := fun r => hhf (η r)
      degree_flip := fun x => ?_
      flip_bijective := ⟨fun x y h => ?_, fun x => ⟨flip x, ?_⟩⟩
      sign_ne_zero := fun x => left_ne_zero_of_mul ((pairingSign_mul_self n _).trans_ne one_ne_zero)
      pairing_image := fun x y => ?_
      orth := fun r x => ?_
      dual := fun r s => ?_
      span_top := ?_
      kills_image := fun x v => ?_
      kills_conjugate := fun r v => ?_ }
  · rw [componentMatrix_eq]
    exact componentVector_eq_zero x.1 x.2.1 (fun s hs => hM.1 x.1 x.2.2 s hs) y hy
  · obtain ⟨_ | _, i, t⟩ := x <;> simp [flip, coordinateDegree] <;> ring
  · obtain ⟨k, z⟩ := x; obtain ⟨k', z'⟩ := y
    simpa [flip] using h
  · simp [flip]
  · rw [hrow, hrow, hvec]
    by_cases h : y = flip x
    · subst h
      rw [if_pos (show im (flip x) = flip (im x) from rfl), if_pos rfl]
      rfl
    · rw [if_neg h, if_neg]
      intro h'
      obtain ⟨k, i, t⟩ := x
      obtain ⟨k', j, t'⟩ := y
      simp only [im, flip, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, ht⟩ := h'
      exact h (by rw [Sum.inl_injective ht]; rfl)
  · rw [hrow, hline, hconj, (hsmul _ _ _).1, hvec, hvec, if_neg (hne₁ _ _).1, hflip,
      if_neg (hne₁ _ _).2, mul_zero]
    exact ⟨rfl, rfl⟩
  · rw [hline, hline, hconj, hconj, (hsmul _ _ _).2, (hsmul _ _ _).1, (hsmul _ _ _).2, hvec, hvec,
      hvec, hflip, if_neg (hne₂ _ _)]
    refine ⟨rfl, ?_, ?_⟩
    · by_cases h : r = s
      · subst h
        rw [if_pos rfl, if_pos rfl]
        exact pairingSign_mul_self n _
      · rw [if_neg h, if_neg fun e => h (η.injective (hli ?_).symm), mul_zero]
        simpa [hflip] using congrArg flip e
    · rw [if_neg fun e => hne₂ (η s) (η r) e.symm, mul_zero, mul_zero]
  · obtain ⟨τ, -⟩ := S.exists_matching hM
    have hLI : LinearIndependent ℝ vec := Fintype.linearIndependent_iff.2 fun g hg a => by
      have := congrArg (fun v => pairingForm W.deg n v (vec (flip a))) hg
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        pairingForm_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] at this
      rw [Finset.sum_eq_single a (fun b _ hb => by
        rw [hvec, if_neg fun e => hb (by simpa [hflip] using (congrArg flip e).symm), mul_zero])
        (by simp), hvec, if_pos rfl] at this
      exact (mul_eq_zero.1 this).resolve_right (hone _)
    have hcard : Fintype.card (Bool × ι × G) = finrank ℝ (Bool × ι × W.Res → ℝ) := by
      rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_congr τ]
    refine eq_top_iff.2 ((hLI.span_eq_top_of_card_eq_finrank' hcard).ge.trans
      (Submodule.span_le.2 ?_))
    have hmem : ∀ l, vec (li l) ∈ Submodule.span ℝ (Set.range (componentMatrix ι M) ∪
        Set.range (fun r => S.line (η r)) ∪ Set.range fun r => S.conjugate (η r)) ∧
        vec (flip (li l)) ∈ Submodule.span ℝ (Set.range (componentMatrix ι M) ∪
        Set.range (fun r => S.line (η r)) ∪ Set.range fun r => S.conjugate (η r)) := by
      intro l
      obtain ⟨r, rfl⟩ := η.surjective l
      refine ⟨Submodule.subset_span (Or.inl (Or.inr ⟨r, hline _⟩)),
        (Submodule.smul_mem_iff _ (hone _)).1 (Submodule.subset_span (Or.inr ⟨r, hconj _⟩))⟩
    rintro _ ⟨⟨k, i, t | u | u⟩, rfl⟩
    · exact Submodule.subset_span (Or.inl (Or.inl ⟨(k, i, t), hrow _⟩))
    · cases k
      exacts [(hmem (true, i, u)).2, (hmem (true, i, u)).1]
    · cases k
      exacts [(hmem (false, i, u)).1, (hmem (false, i, u)).2]
  · rw [componentMatrix_eq]
    exact actionValue_kills x.1 x.2.1 (differential_image hM hW' _ _) v
  · have hl : ∀ (a : ℝ) (u w : Bool × ι × W.Res → ℝ),
        (actionValue W u w = 0 ∧ actionValue W w u = 0) →
          actionValue W (a • u) w = 0 ∧ actionValue W w (a • u) = 0 := fun a u w hu =>
      ⟨by rw [← actionForm_apply, map_smul, LinearMap.smul_apply, actionForm_apply, hu.1,
          smul_zero],
        by rw [← actionForm_apply, map_smul, actionForm_apply, hu.2, smul_zero]⟩
    rcases η r with ⟨_ | _, i, u⟩
    · exact hl _ _ _ (actionValue_kills true i (differential_dual hM hW' S u).1 v)
    · exact hl _ _ _ (actionValue_kills false i (differential_dual hM hW' S u).2 v)

end Standard

/-! ### Two reductions -/

section Comparison

variable {gf gf' : GaugeFixing P} {c : ResidualBases gf} {c' : ResidualBases gf'}
  {M : Bool → (ResidualSpace.ofBases c).Res → W.Res → ℝ} {M' : Bool → (ResidualSpace.ofBases
      c').Res → W.Res → ℝ}

/-- The class of a vector of cohomological residual fields. -/
theorem classA_cycleForm_ofBases (p : Fin (n + 2)) (w : cycles (ResidualSpace.ofBases c) p) :
    P.classA p (cycleForm (ResidualSpace.ofBases c) p w) = ∑ j, w.1 ⟨p, j⟩ • c.basisA p j := by
  have h : cycleForm (ResidualSpace.ofBases c) p w =
      gf.repA p (∑ j, w.1 ⟨p, j⟩ • c.basisA p j) :=
    closed_ext fun x u => (formA_apply _ _ _ x u).trans
      (sum_representatives c p w.1 (fun r hr => w.2.1 r fun e => hr (Fin.ext e)) x u)
  rw [h, gf.classA_repA]

variable (hM : IsResidualReduction W (ResidualSpace.ofBases c) M)
  (hM' : IsResidualReduction W (ResidualSpace.ofBases c') M')

include hM hM'

omit hM hM' in
/-- **The class of a cycle in the coordinates of a reduction.** -/
theorem classA_cycleForm_eq_sum (hM : IsResidualReduction W (ResidualSpace.ofBases c) M)
    (p : Fin (n + 2)) (a : cycles W p) :
    P.classA p (cycleForm W p a) = ∑ j, projection M a.1 ⟨p, j⟩ • c.basisA p j := by
  obtain ⟨a, ha⟩ := a
  have hw : projection M a ∈ cycles (ResidualSpace.ofBases c) p :=
    ⟨isHomogeneous_projection hM ha.1,
      funext fun s => (differentialA_apply _ _ _).trans (Finset.sum_eq_zero fun _ _ => mul_zero _)⟩
  obtain ⟨hmem, he⟩ := classA_embedding hM ⟨_, hw⟩
  have hd : a - embedding M (projection M a) ∈ cycles W p := sub_mem ha hmem
  obtain ⟨b, hb, -, hDb⟩ := exists_primitive_of_projection_eq_zero hM hd
    (by rw [map_sub, projection_embedding hM, sub_self])
  have hzero : P.classA p (cycleForm W p ⟨_, hd⟩) = 0 := by
    rcases Nat.eq_zero_or_pos (p : ℕ) with hp | hp
    · have : (⟨_, hd⟩ : cycles W p) = 0 := Subtype.ext (by
        show a - embedding M (projection M a) = 0
        rw [← hDb, show b = 0 from funext fun r => hb r (by omega), map_zero])
      rw [this, map_zero, map_zero]
    · obtain ⟨q, hq⟩ : ∃ q, (p : ℕ) = q + 1 := ⟨p - 1, by omega⟩
      have key : ∀ (p' : ℕ), p' = q + 1 → ∀ h : differentialA W b ∈ cycles W p',
          P.classA p' (cycleForm W p' ⟨_, h⟩) = 0 := by
        rintro p' rfl h
        exact (Submodule.Quotient.mk_eq_zero _).2
          ⟨formA W q b, extDeriv_formA W q b fun r hr => hb r (by omega)⟩
      have h2 := key p hq (hDb ▸ hd)
      simpa only [hDb] using h2
  refine (congrArg (fun z : cycles W p => P.classA p (cycleForm W p z))
    (show (⟨a, ha⟩ : cycles W p) = ⟨_, hd⟩ + ⟨_, hmem⟩ from
      Subtype.ext (sub_add_cancel _ _).symm)).trans ?_
  rw [map_add, map_add, hzero, zero_add, he, classA_cycleForm_ofBases]

omit hM in
/-- The rows of a reduction are cycles in the classes of the basis. -/
theorem classA_reduction_row (p : Fin (n + 2)) (i : Fin (c'.rank p)) :
    ∃ ha : M' true ⟨p, i⟩ ∈ cycles W p,
      P.classA p (cycleForm W p ⟨_, ha⟩) = c'.basisA p i := by
  let a := M' true ⟨p, i⟩
  have ha : a ∈ cycles W p :=
    ⟨fun r hr => hM'.1 true ⟨p, i⟩ r hr, differential_image hM' (fun _ _ => rfl) true ⟨p, i⟩⟩
  refine ⟨ha, ?_⟩
  let t₀ : (ResidualSpace.ofBases c').Res := ⟨p, i⟩
  have hsingle : (Pi.single t₀ 1 : (ResidualSpace.ofBases c').Res → ℝ) ∈
      cycles (ResidualSpace.ofBases c') p :=
    ⟨fun r hr => Pi.single_eq_of_ne (fun e : r = t₀ => hr (congrArg (fun z => (z.1 : ℕ)) e)) _,
      funext fun s => (differentialA_apply _ _ _).trans (Finset.sum_eq_zero fun _ _ => mul_zero _)⟩
  obtain ⟨hmem, he⟩ := classA_embedding hM' ⟨_, hsingle⟩
  have hemb : embedding M' (Pi.single t₀ 1) = a := funext fun r => by
    rw [embedding_apply, Finset.sum_eq_single t₀
      (fun t _ ht => by rw [Pi.single_eq_of_ne ht, zero_mul]) (by simp), Pi.single_eq_same,
      one_mul]
  rw [show (⟨a, ha⟩ : cycles W p) = ⟨_, hmem⟩ from Subtype.ext hemb.symm, he,
    classA_cycleForm_ofBases]
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
  · show (Pi.single t₀ (1 : ℝ) : (ResidualSpace.ofBases c').Res → ℝ) ⟨p, j⟩ • c'.basisA p j = 0
    have e : (Pi.single t₀ (1 : ℝ) : (ResidualSpace.ofBases c').Res → ℝ) ⟨p, j⟩ = 0 :=
      (Pi.single_apply _ _ _).trans (if_neg (by
        intro e
        simp only [t₀] at e
        injection e with e₁ e₂
        exact hj e₂))
    rw [e, zero_smul]
  · show (Pi.single t₀ (1 : ℝ) : (ResidualSpace.ofBases c').Res → ℝ) t₀ • c'.basisA p i = _
    rw [Pi.single_eq_same, one_smul]

/-- **The second reduction in the coordinates of the first is the matrix of the classes.** -/
theorem sum_projection_smul_basis (p : Fin (n + 2)) (i : Fin (c'.rank p)) :
    ∑ j, projection M (M' true ⟨p, i⟩) ⟨p, j⟩ • c.basisA p j = c'.basisA p i := by
  obtain ⟨ha, h⟩ := classA_reduction_row hM' p i
  exact ((classA_cycleForm_eq_sum hM p ⟨_, ha⟩).symm.trans h)

/-- The pairings of the second reduction with the first compose to a reduction's pairing. -/
theorem sum_projection_mul_projection (t t' : (ResidualSpace.ofBases c').Res) :
    ∑ u, (∑ r, M' true t r * M false u r) * (∑ r, M' false t' r * M true u r) =
      if t = t' then 1 else 0 := by
  obtain ⟨p, i⟩ := t
  let a := M' true ⟨p, i⟩
  let d := a - embedding M (projection M a)
  have hd : d ∈ cycles W p := by
    refine sub_mem ⟨fun r hr => hM'.1 true ⟨p, i⟩ r hr, differential_image hM' (fun _ _ => rfl)
        true ⟨p, i⟩⟩ ?_
    exact ⟨isHomogeneous_embedding hM (isHomogeneous_projection hM fun r hr =>
      hM'.1 true ⟨p, i⟩ r hr), (differentialA_embedding hM _).trans (by
        rw [show differentialA (ResidualSpace.ofBases c) (projection M a) = 0 from funext fun s =>
          (differentialA_apply _ _ _).trans (Finset.sum_eq_zero fun _ _ => mul_zero _), map_zero])⟩
  obtain ⟨b, -, -, hDb⟩ := exists_primitive_of_projection_eq_zero hM hd
    (by rw [map_sub, projection_embedding hM, sub_self])
  have h0 : ∑ r, d r * M' false t' r = 0 := by
    rw [← hDb]
    simp only [differentialA_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Finset.mul_sum]
    have := congrFun (differential_image hM' (fun _ _ => rfl) false t') s
    rw [cond_false, differentialB_apply] at this
    rw [this, Pi.zero_apply, mul_zero]
  refine Eq.trans ?_ (hM'.2.1 ⟨p, i⟩ t')
  have hsplit : ∀ r, a r = d r + embedding M (projection M a) r := fun r => by simp [d]
  show _ = ∑ r, a r * M' false t' r
  rw [show (∑ r, a r * M' false t' r) = (∑ r, d r * M' false t' r) +
      ∑ r, embedding M (projection M a) r * M' false t' r by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [hsplit r, add_mul], h0, zero_add]
  simp only [embedding_apply, Finset.sum_mul (ι := (ResidualSpace.ofBases c).Res), mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, projection_apply]
  exact congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun r _ => mul_comm _ _)

/-- The change of the coordinates of the fields along the gauge fixings. -/
def fieldEquiv (ι : Type) (c : ResidualBases gf) (c' : ResidualBases gf') :
    Bool × ι × (ResidualSpace.ofBases c').Res ≃ Bool × ι × (ResidualSpace.ofBases c).Res :=
  (Equiv.refl Bool).prodCongr ((Equiv.refl ι).prodCongr (resEquiv c c'))

omit hM hM' [Fintype ι] in
/-- The change of the coordinates keeps the degrees. -/
theorem coordinateDegree_fieldEquiv (x : Bool × ι × (ResidualSpace.ofBases c').Res) :
    coordinateDegree (ResidualSpace.ofBases c).deg (fieldEquiv ι c c' x) =
      coordinateDegree (ResidualSpace.ofBases c').deg x := by
  obtain ⟨_ | _, i, ⟨p, j⟩⟩ := x <;> rfl

variable {N₀ : Bool → (ResidualSpace.ofBases c').Res → (ResidualSpace.ofBases c).Res → ℝ}
  (hN₀ : IsResidualReduction (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') N₀)

include hN₀

/-- **Both halves of the second reduction in the coordinates of the first form the reduction
between the gauge fixings.** -/
theorem sum_mul_eq_reduction (k : Bool) (t : (ResidualSpace.ofBases c').Res)
    (u : (ResidualSpace.ofBases c).Res) : ∑ r, M' k t r * M (!k) u r = N₀ k t u := by
  let Nc : Bool → (ResidualSpace.ofBases c').Res → (ResidualSpace.ofBases c).Res → ℝ :=
    fun k t u => ∑ r, M' k t r * M (!k) u r
  have hNdeg : ∀ k (t : (ResidualSpace.ofBases c').Res) (u : (ResidualSpace.ofBases c).Res),
      (ResidualSpace.ofBases c).deg u ≠ (ResidualSpace.ofBases c').deg t → Nc k t u = 0 :=
    fun k t u h => Finset.sum_eq_zero fun r _ => by
      by_cases hr : W.deg r = (ResidualSpace.ofBases c').deg t
      · rw [hM.1 (!k) u r fun e => h ((hr.symm.trans e).symm), mul_zero]
      · rw [hM'.1 k t r hr, zero_mul]
  have htrue : ∀ t u, Nc true t u = N₀ true t u := by
    rintro ⟨p, i⟩ ⟨q, j⟩
    by_cases hpq : q = p
    · subst hpq
      have h1 := sum_projection_smul_basis hM hM' q i
      rw [← reduction_true hN₀ q i, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
      simp only [← sub_smul] at h1
      have h2 := Fintype.linearIndependent_iff.1 (c.basisA q).linearIndependent _ h1 j
      exact (projection_apply (M := M) (M' true ⟨q, i⟩) ⟨q, j⟩).symm.trans (sub_eq_zero.1 h2)
    · rw [hNdeg true ⟨p, i⟩ ⟨q, j⟩ fun e => hpq (Fin.ext e), reduction_eq_zero hN₀ true hpq i j]
  let T₀ : Bool → Matrix (ResidualSpace.ofBases c').Res (ResidualSpace.ofBases c').Res ℝ := fun k =>
    Matrix.of fun t t' => N₀ k t (resEquiv c c' t')
  let T₁ : Bool → Matrix (ResidualSpace.ofBases c').Res (ResidualSpace.ofBases c').Res ℝ := fun k =>
    Matrix.of fun t t' => Nc k t (resEquiv c c' t')
  have hfalse : ∀ t u, Nc false t u = N₀ false t u := by
    have e₀ : T₀ true * (T₀ false).transpose = 1 := by
      ext t t'
      rw [Matrix.mul_apply, Matrix.one_apply, ← hN₀.2.1 t t']
      exact (resEquiv c c').sum_comp fun u => N₀ true t u * N₀ false t' u
    have e₁ : T₁ true * (T₁ false).transpose = 1 := by
      ext t t'
      rw [Matrix.mul_apply, Matrix.one_apply, ← sum_projection_mul_projection hM hM' t t']
      exact (resEquiv c c').sum_comp fun u => Nc true t u * Nc false t' u
    rw [show T₁ true = T₀ true from Matrix.ext fun t t' => htrue t _] at e₁
    have e := left_inv_eq_right_inv (mul_eq_one_comm.1 e₀) e₁
    intro t u
    obtain ⟨t', rfl⟩ := (resEquiv c c').surjective u
    exact (congrFun (congrFun e t') t).symm
  cases k
  exacts [hfalse t u, htrue t u]

/-- **The coefficients of the second reduction's images in the first one's frame.** -/
theorem imageCoefficient_reduction :
    (Matrix.of fun x x' => imageCoefficient (componentMatrix ι M) flip
      (flipSign (ResidualSpace.ofBases c)) (componentMatrix ι M' x) (fieldEquiv ι c c' x')) =
      Matrix.of fun x x' => componentMatrix ι N₀ x (fieldEquiv ι c c' x') := by
  ext x x'
  obtain ⟨k, i, t⟩ := x
  obtain ⟨k', j, t'⟩ := x'
  simp only [Matrix.of_apply, imageCoefficient, componentMatrix_eq, flipSign]
  show coordinatePairing n W.deg (componentVector k i (M' k t))
      (componentVector (!k') j (M (!k') (resEquiv c c' t'))) /
    pairingSign n ((ResidualSpace.ofBases c).deg (resEquiv c c' t')) =
    componentVector k i (N₀ k t) (k', j, resEquiv c c' t')
  rw [coordinatePairing_componentVector, componentVector_apply]
  have hN := sum_mul_eq_reduction hM hM' hN₀ k t (resEquiv c c' t')
  by_cases hk : k' = k ∧ j = i
  · obtain ⟨rfl, rfl⟩ := hk
    rw [if_pos ⟨by simp, rfl⟩, if_pos ⟨rfl, rfl⟩,
      sum_pairingSign_mul (deg := W.deg) (p := (ResidualSpace.ofBases c').deg t) (fun r hr => hM'.1
          _ t r hr),
      ← hN]
    by_cases hd : (ResidualSpace.ofBases c).deg (resEquiv c c' t') = (ResidualSpace.ofBases c').deg
        t
    · rw [hd, mul_div_cancel_left₀]
      exact left_ne_zero_of_mul ((pairingSign_mul_self n _).trans_ne one_ne_zero)
    · rw [show (∑ r, M' k' t r * M (!k') (resEquiv c c' t') r) = 0 from
        hN.trans (hN₀.1 k' t _ hd), mul_zero, zero_div]
  · rw [if_neg hk, if_neg, zero_div]
    rintro ⟨hne, rfl⟩
    exact hk ⟨by cases k <;> cases k' <;> simp at hne ⊢, rfl⟩

omit hM hM' in
/-- **The Berezinian of the change of the classes.** -/
theorem parityBerezinian_reduction
    {i : DecidableEq (Bool × ι × (ResidualSpace.ofBases c').Res)} :
    @parityBerezinian _ _ i (coordinateDegree (ResidualSpace.ofBases c').deg)
        (Matrix.of fun x x' => componentMatrix ι N₀ x (fieldEquiv ι c c' x')) =
      (basisFactor c c' ^ Fintype.card ι) ^ 2 := by
  obtain rfl : i = fun a b => instDecidableEqProd a b := Subsingleton.elim _ _
  let σN : (Bool × ι × (ResidualSpace.ofBases c').Res) ⊕ Fin 0 ⊕ Fin 0 ≃
      Bool × ι × (ResidualSpace.ofBases c).Res := (Equiv.sumEmpty _ _).trans (fieldEquiv ι c c')
  have hσN : ∀ z, Even (coordinateDegree (ResidualSpace.ofBases c).deg (σN z)) ↔
      Even (frameDegree (ResidualSpace.ofBases c').deg (fun r : Fin 0 => r.elim0) z) := by
    rintro (x | r | r)
    · exact iff_of_eq (congrArg Even (coordinateDegree_fieldEquiv x))
    · exact r.elim0
    · exact r.elim0
  rw [← frameBerezinian_change hN₀ (fun r => r.elim0) (fun r => r.elim0) σN hσN]
  let E := Equiv.sumEmpty (Bool × ι × (ResidualSpace.ofBases c').Res) (Fin 0 ⊕ Fin 0)
  have key : ∀ (Q : ℤ → Prop) [DecidablePred Q],
      ((Matrix.of fun x x' : Bool × ι × (ResidualSpace.ofBases c').Res => componentMatrix ι N₀ x
          (fieldEquiv ι c c' x')).submatrix
        (fun a : {a // Q (coordinateDegree (ResidualSpace.ofBases c').deg a)} => a.1) (fun a =>
            a.1)).det =
      (Matrix.of fun (x y : {x // Q (frameDegree (ResidualSpace.ofBases c').deg (fun r : Fin 0 =>
          r.elim0) x)}) =>
        Sum.elim (componentMatrix ι N₀) (Sum.elim (fun r => r.elim0) fun r => r.elim0) x.1
          (σN y.1)).det := fun Q _ => by
    have hE : ∀ x, Q (frameDegree (ResidualSpace.ofBases c').deg (fun r : Fin 0 => r.elim0) x) ↔
        Q (coordinateDegree (ResidualSpace.ofBases c').deg (E x)) := by
      rintro (x | r | r)
      exacts [Iff.rfl, r.elim0, r.elim0]
    refine (Matrix.det_submatrix_equiv_self (E.subtypeEquiv hE) _).symm.trans
      (congrArg Matrix.det (Matrix.ext fun x y => ?_))
    obtain ⟨x | r | r, hx⟩ := x
    · obtain ⟨y | r | r, hy⟩ := y
      exacts [rfl, r.elim0, r.elim0]
    · exact r.elim0
    · exact r.elim0
  rw [parityBerezinian, key Even, key Odd]
  rfl

omit hM hM' in
/-- The change of the classes is invertible. -/
theorem det_reduction_ne_zero :
    (Matrix.of fun x x' => componentMatrix ι N₀ x (fieldEquiv ι c c' x')).det ≠ 0 := by
  set Θ := Matrix.of fun x x' => componentMatrix ι N₀ x (fieldEquiv ι c c' x') with hΘdef
  have hpos : 0 < parityBerezinian (coordinateDegree (ResidualSpace.ofBases c').deg) Θ := by
    rw [parityBerezinian_reduction hN₀]; exact pow_pos (pow_pos (basisFactor_pos c c') _) _
  obtain ⟨h1, h2⟩ := div_ne_zero_iff.1 hpos.ne'
  rw [Matrix.twoBlockTriangular_det Θ (fun x => Even (coordinateDegree (ResidualSpace.ofBases
      c').deg x))
    fun x hx y hy => ?_]
  · refine mul_ne_zero (fun e => h1 (by rw [abs_eq_zero]; exact e)) fun e => h2 ?_
    rw [abs_eq_zero, ← e]
    exact Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight fun r =>
      (Int.not_even_iff_odd (n := coordinateDegree (ResidualSpace.ofBases c').deg r)).symm)
      (Θ.toSquareBlockProp fun x => ¬ Even (coordinateDegree (ResidualSpace.ofBases c').deg x))
  · rw [hΘdef, Matrix.of_apply, componentMatrix_eq]
    refine componentVector_eq_zero x.1 x.2.1 (fun s hs => hN₀.1 x.1 x.2.2 s hs) _ ?_
    rw [coordinateDegree_fieldEquiv]
    exact fun e => hx (by rw [show coordinateDegree (ResidualSpace.ofBases c').deg x =
      coordinateDegree (ResidualSpace.ofBases c').deg y from e.symm]; exact hy)

omit hN₀

/-- **The Gaussian factors of frames along reductions to cohomological residual fields differ by
the change of the classes.** -/
theorem gaussianFactor_frame_eq {m m' : ℕ} {de : Fin m → ℤ} {de' : Fin m' → ℤ}
    {e f : Fin m → Bool × ι × W.Res → ℝ} {e' f' : Fin m' → Bool × ι × W.Res → ℝ}
    (σ : (Bool × ι × (ResidualSpace.ofBases c).Res) ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res)
    (σ' : (Bool × ι × (ResidualSpace.ofBases c').Res) ⊕ Fin m' ⊕ Fin m' ≃ Bool × ι × W.Res)
    (hdeg : ∀ r y, (coordinateDegree W.deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree W.deg y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0 ∧
      coordinatePairing n W.deg (f r) (componentMatrix ι M x) = 0)
    (hdual : ∀ r s, coordinatePairing n W.deg (e r) (e s) = 0 ∧
      coordinatePairing n W.deg (e r) (f s) = if r = s then 1 else 0)
    (hpar : ∀ z, Even (coordinateDegree W.deg (σ z)) ↔
      Even (frameDegree (ResidualSpace.ofBases c).deg de z))
    (hq : (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0)
    (hdeg' : ∀ r y, (coordinateDegree W.deg y ≠ de' r → e' r y = 0) ∧
      (coordinateDegree W.deg y ≠ -1 - de' r → f' r y = 0))
    (horth' : ∀ r x, coordinatePairing n W.deg (e' r) (componentMatrix ι M' x) = 0 ∧
      coordinatePairing n W.deg (f' r) (componentMatrix ι M' x) = 0)
    (hdual' : ∀ r s, coordinatePairing n W.deg (e' r) (e' s) = 0 ∧
      coordinatePairing n W.deg (e' r) (f' s) = if r = s then 1 else 0)
    (hpar' : ∀ z, Even (coordinateDegree W.deg (σ' z)) ↔
      Even (frameDegree (ResidualSpace.ofBases c').deg de' z))
    (hq' : (Matrix.of fun r s => actionValue W (e' r) (e' s)).det ≠ 0) :
    gaussianFactor de' (Matrix.of fun r s => actionValue W (e' r) (e' s))
        (frameBerezinian (ResidualSpace.ofBases c').deg de' σ' (componentMatrix ι M') e' f') =
      HahnSeries.single 0 ((basisFactor c c' ^ Fintype.card ι : ℝ) : ℂ) *
        gaussianFactor de (Matrix.of fun r s => actionValue W (e r) (e s))
          (frameBerezinian (ResidualSpace.ofBases c).deg de σ (componentMatrix ι M) e f) := by
  obtain ⟨S⟩ := exists_splitting hM
  let L := Bool × ι × S.Index
  obtain ⟨τ, -⟩ := S.exists_matching hM
  have hLm : Fintype.card L = m ∧ m = m' := by
    have h := Fintype.card_congr σ
    have h' := Fintype.card_congr σ'
    have hτ := Fintype.card_congr τ
    have hν : Fintype.card (ResidualSpace.ofBases c').Res =
        Fintype.card (ResidualSpace.ofBases c).Res := Fintype.card_congr (resEquiv c c')
    simp only [L, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      at h h' hτ ⊢
    rw [hν] at h'
    rw [← hτ] at h h'
    replace h : 2 * (Fintype.card ι * Fintype.card (ResidualSpace.ofBases c).Res) + (m + m) =
        2 * (Fintype.card ι * (Fintype.card (ResidualSpace.ofBases c).Res +
          (Fintype.card S.Index + Fintype.card S.Index))) := h
    replace h' : 2 * (Fintype.card ι * Fintype.card (ResidualSpace.ofBases c).Res) + (m' + m') =
        2 * (Fintype.card ι * (Fintype.card (ResidualSpace.ofBases c).Res +
          (Fintype.card S.Index + Fintype.card S.Index))) := h'
    simp only [Nat.mul_add] at h h'
    omega
  obtain ⟨hL, rfl⟩ := hLm
  let η : Fin m ≃ L := (Fintype.equivFinOfCardEq hL).symm
  have hS := isStandardFrame ι hM (fun _ _ => rfl) S η
  obtain ⟨⟨π, hπ⟩, hq₀, hA⟩ := hS.exists_perm_degree (fun r y => (hdeg r y).1) hq
  obtain ⟨⟨π', hπ'⟩, -, hA'⟩ := hS.exists_perm_degree (fun r y => (hdeg' r y).1) hq'
  let X := Bool × ι × (ResidualSpace.ofBases c).Res
  let σ₀ : X ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res :=
    ((Equiv.refl X).sumCongr (π.sumCongr π)).symm.trans σ
  have hpar₀ : ∀ z, Even (coordinateDegree W.deg (σ₀ z)) ↔
      Even (Sum.elim (coordinateDegree (ResidualSpace.ofBases c).deg)
        (Sum.elim (fun r => S.lineDegree (η r)) fun r => -1 - S.lineDegree (η r)) z) := by
    intro z
    obtain ⟨z, rfl⟩ := ((Equiv.refl X).sumCongr (π.sumCongr π)).surjective z
    simp only [σ₀, Equiv.trans_apply, Equiv.symm_apply_apply]
    refine (hpar z).trans ?_
    rcases z with x | r | r <;> simp [frameDegree, hπ]
  have hkill : ∀ x v, actionValue W (componentMatrix ι M x) v = 0 :=
    fun x v => (hS.kills_image x v).1
  have hkill' : ∀ x v, actionValue W (componentMatrix ι M' x) v = 0 := fun x v => by
    rw [componentMatrix_eq]
    exact (actionValue_kills x.1 x.2.1 (differential_image hM' (fun _ _ => rfl) _ _) v).1
  have hdimg : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree (ResidualSpace.ofBases c).deg x →
      componentMatrix ι M x y = 0 := hS.degree_image
  have hdimg' : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree (ResidualSpace.ofBases c').deg x
      →
      componentMatrix ι M' x y = 0 := fun x y hy => by
    rw [componentMatrix_eq]
    exact componentVector_eq_zero x.1 x.2.1 (fun s hs => hM'.1 x.1 x.2.2 s hs) y hy
  have hΘ₁ : (Matrix.of fun x x' : X => imageCoefficient (componentMatrix ι M) flip (flipSign
      (ResidualSpace.ofBases c))
      (componentMatrix ι M x) ((Equiv.refl X) x')) = 1 := by
    ext x x'
    rw [Matrix.of_apply, imageCoefficient, hS.pairing_image, Equiv.refl_apply, Matrix.one_apply]
    by_cases h : x = x'
    · subst h; rw [if_pos rfl, if_pos rfl, div_self (hS.sign_ne_zero x)]
    · rw [if_neg h, if_neg fun e => h (hS.flip_bijective.1 e).symm, zero_div]
  obtain ⟨N₀, hN₀⟩ :=
    exists_isResidualReduction_ofBases (ResidualSpace.ofBases c) c'
  have hΘ := imageCoefficient_reduction (ι := ι) hM hM' hN₀
  have hΘne := det_reduction_ne_zero (ι := ι) hN₀
  rw [← hΘ] at hΘne
  have h₁ := gaussianFactor_frameChange hS hq₀ (Equiv.refl X)
    (d' := coordinateDegree (ResidualSpace.ofBases c).deg) (fun _ => rfl) σ₀ σ π hπ hpar₀
    (fun z => (hpar z).trans Iff.rfl) hdimg hkill hdeg horth hdual hA
    (by rw [hΘ₁]; convert (Matrix.det_one (R := ℝ) (n := X)).trans_ne one_ne_zero using 3)
  have h₂ := gaussianFactor_frameChange hS hq₀ (fieldEquiv ι c c') coordinateDegree_fieldEquiv σ₀
      σ' π' hπ' hpar₀
    (fun z => (hpar' z).trans Iff.rfl) hdimg' hkill' hdeg' horth' hdual' hA' (by convert hΘne)
  rw [parityBerezinian_eq_one _ hΘ₁, Real.sqrt_one, Complex.ofReal_one, mul_one] at h₁
  rw [← h₁, hΘ, parityBerezinian_reduction hN₀,
    Real.sqrt_sq (pow_nonneg (basisFactor_pos c c').le _),
    parityBerezinian_eq_frameBerezinian, parityBerezinian_eq_frameBerezinian] at h₂
  have hcE : Fintype.card {r // Even (de' r)} = Fintype.card {r // Even (de r)} :=
    Fintype.card_congr ((π'.trans π.symm).subtypeEquiv fun r => by simp [hπ, hπ'])
  have hcO : Fintype.card {r // Odd (de' r)} = Fintype.card {r // Odd (de r)} :=
    Fintype.card_congr ((π'.trans π.symm).subtypeEquiv fun r => by simp [hπ, hπ'])
  rw [gaussianFactor, gaussianFactor, hcE, hcO, HahnSeries.single_mul_single, zero_add]
  refine congrArg _ (Eq.trans ?_ (mul_comm _ _))
  exact h₂

/-- **The constants of fibre integrals to cohomological residual fields differ by the change of
the classes.** -/
theorem fibreConstant_eq
    {Ψ₀ : List (compositeSpace n P.N ι (ResidualSpace.ofBases c).Res P.aPart (ResidualSpace.ofBases
        c).deg).Point → StateRing}
    {Ψ₀' : List (compositeSpace n P.N ι (ResidualSpace.ofBases c').Res P.aPart
        (ResidualSpace.ofBases c').deg).Point →
      StateRing}
    {κ κ' : LaurentSeries ℂ}
    (hF : ∃ L, IsFibreIntegral n P.aPart W.deg (ResidualSpace.ofBases c).deg (componentMatrix ι M) L
      (exp W.residualAction) Ψ₀ κ)
    (hF' : ∃ L, IsFibreIntegral n P.aPart W.deg (ResidualSpace.ofBases c').deg
      (componentMatrix ι M') L (exp W.residualAction) Ψ₀' κ') :
    κ' = HahnSeries.single 0 ((basisFactor c c' ^ Fintype.card ι : ℝ) : ℂ) * κ := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, hdeg, horth, hdual, -, hpar, -, -, hq, -, hg, heq, -, rfl⟩ :=
    hF
  obtain ⟨_, m', de', e', f', σ', q', g', -, hdeg', horth', hdual', -, hpar', -, -, hq', -, hg',
    heq', -, rfl⟩ := hF'
  obtain rfl := quadraticExponent_eq (fun r y => (hdeg r y).1) hg heq
  obtain rfl := quadraticExponent_eq (fun r y => (hdeg' r y).1) hg' heq'
  exact gaussianFactor_frame_eq hM hM' σ σ' hdeg horth hdual hpar hq hdeg' horth' hdual' hpar' hq'

end Comparison

/-- **The torsion factor of a space of residual fields does not depend on the gauge fixing, the
coordinates, the reduction or the lines of the fibre integral.** -/
theorem isTorsionFactor_unique {κ₁ κ₂ : LaurentSeries ℂ} (h₁ : W.IsTorsionFactor ι κ₁)
    (h₂ : W.IsTorsionFactor ι κ₂) : κ₁ = κ₂ := by
  obtain ⟨gf, c, M, Ψ₀, κ₀, hM, hF, hτ⟩ := h₁
  obtain ⟨gf', c', M', Ψ₀', κ₀', hM', hF', hτ'⟩ := h₂
  have hne : κ₁ * κ₀ ≠ 0 := by
    obtain ⟨k, b, t, -, ht, e⟩ := hτ
    rw [e]
    refine HahnSeries.single_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero ?_ ?_)
      (Complex.ofReal_ne_zero.2 ht.pos.ne')))
    · exact Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 (by positivity)))
    · exact Complex.cpow_ne_zero_iff.2 (Or.inl (by simp))
  have h := torsionFactor_change c c' hτ hτ'
  rw [fibreConstant_eq hM hM' hF hF'] at h
  have hR : (HahnSeries.single 0 ((basisFactor c c' ^ Fintype.card ι : ℝ) : ℂ) :
      LaurentSeries ℂ) ≠ 0 :=
    HahnSeries.single_ne_zero (Complex.ofReal_ne_zero.2 (pow_pos (basisFactor_pos c c') _).ne')
  exact (mul_right_cancel₀ (mul_ne_zero hR (right_ne_zero_of_mul hne))
    (h.trans (by ring))).symm

end QuantisationTheory.BVBFV
