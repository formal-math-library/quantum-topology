import Canon.Bridge.Proofs.QuantumGroup.Formal.Twist
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalElements
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalUniversalRMatrix

/-!
# The ribbon element and the twist forms of the quantum group over formal power series

`Canon.FormalQuantumGroup.IsRibbonSum` and the relations for the values of the twist forms are
stated in `U_√ℏ`, a quotient of series over a free algebra in which `ℏ` is the square of the
variable.  The ribbon element is the official `Hadic.ribbonElement` of `U_ℏ`, read in `U_√ℏ`, and
the values are those of the official twist forms of the core subalgebra, of which there is exactly
one for each sign and each presentation of the clasp element (`Bridge.UhFormal.exists_twistForms`).

## Main results

* `isRibbonSum_iff`: the ribbon element.
* `isTwistFormValue_iff`: the twist forms.
* `isTwistTensorValue_iff`: the completed tensor products of twist forms.
-/

noncomputable section

namespace Published3.Links.FormalTwistForm

open PowerSeries QuantumGroup Canon.FormalQuantumGroup Bridge.UhFormal
open QuantumGroup.UhB (halfParameter)
open Published3.Links.FormalQuantumGroup (equiv equiv_K equiv_antipode uhSquare uhSquare_tmul
  uhSquare_universalRMatrix)

section Semilinear

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- A ring homomorphism that carries `ℏ` to `ℏ ^ 2` and respects the linear maps `S` carries the
ribbon element of a two-tensor to the ribbon element of its image. -/
theorem map_ribbonFormula (Θ : A →+* B)
    (hΘ : ∀ (n : ℕ) (x : A), Θ ((X : k⟦X⟧) ^ n • x) = (X : k⟦X⟧) ^ (2 * n) • Θ x)
    (Θ₂ : Hadic.completedTensor k A A →+ Hadic.completedTensor k B B)
    (hΘ₂ : ∀ (n : ℕ) (z : Hadic.completedTensor k A A),
      Θ₂ ((X : k⟦X⟧) ^ n • z) = (X : k⟦X⟧) ^ (2 * n) • Θ₂ z)
    (hmul : ∀ a b, Θ₂ (Hadic.tmul k a b) = Hadic.tmul k (Θ a) (Θ b))
    {S : A →ₗ[k⟦X⟧] A} {S' : B →ₗ[k⟦X⟧] B} (hS : ∀ a, Θ (S a) = S' (Θ a)) (g : A)
    (z : Hadic.completedTensor k A A) :
    Θ (Hadic.ribbonFormula k S z g) = Hadic.ribbonFormula k S' (Θ₂ z) (Θ g) := by
  rw [← sub_eq_zero]
  refine (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨s, y, rfl⟩ := Hadic.exists_eq_toCompletion_add_smul k _ z n
  have hs : Θ (Hadic.ribbonFormula k S (Hadic.toCompletion k _ s) g) =
      Hadic.ribbonFormula k S' (Θ₂ (Hadic.toCompletion k _ s)) (Θ g) := by
    induction s using TensorProduct.induction_on with
    | zero => simp [Hadic.ribbonFormula]
    | tmul a b =>
      change Θ (Hadic.ribbonFormula k S (Hadic.tmul k a b) g) =
        Hadic.ribbonFormula k S' (Θ₂ (Hadic.tmul k a b)) (Θ g)
      rw [hmul, Hadic.ribbonFormula, Hadic.ribbonFormula, Hadic.completionLinearLift_lift_tmul,
        Hadic.completionLinearLift_lift_tmul]
      simp [hS]
    | add u v hu hv =>
      simp only [Hadic.ribbonFormula, map_add] at hu hv ⊢
      rw [hu, hv]
  refine ⟨(X : k⟦X⟧) ^ n • (Θ (Hadic.ribbonFormula k S y g) -
    Hadic.ribbonFormula k S' (Θ₂ y) (Θ g)), ?_⟩
  rw [smul_smul, ← pow_add, ← two_mul, smul_sub]
  simp only [Hadic.ribbonFormula, map_add, map_smul, hΘ, hΘ₂] at hs ⊢
  rw [hs]
  abel

end Semilinear

section Ribbon

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I}

variable (k C) in
/-- The official quantum group `U_ℏ` in `U_√ℏ`, by the substitution of the square of the variable
for `ℏ`. -/
def toSqrt : UhB k C (halfParameter k) →+* U k C :=
  (ofFormal C).comp (equiv C (scaling k C) (scaling_val k C)).symm.toRingEquiv.toRingHom

omit [Fintype I] [DecidableEq I] in
/-- The value of the substitution. -/
theorem toSqrt_equiv (x : Canon.FormalQuantumGroup C.toOther.a (scaling k C)) :
    toSqrt k C (equiv C (scaling k C) (scaling_val k C) x) = ofFormal C x :=
  congrArg (ofFormal C) ((equiv C (scaling k C) (scaling_val k C)).symm_apply_apply x)

variable (k C) in
/-- The substitution on the completed tensor squares. -/
def toSqrtSquare : Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))
    →+ Hadic.completedTensor k (U k C) (U k C) :=
  ((square k C).symm.toLinearMap.toAddMonoidHom.comp
    (tensorToRoot C.toOther.a (scaling k C) 2).toAddMonoidHom).comp
      (uhSquare (scaling_val k C)).toLinearMap.toAddMonoidHom

omit [Fintype I] [DecidableEq I] in
/-- The value of the substitution on the completed tensor squares. -/
theorem square_toSqrtSquare
    (z : Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))) :
    square k C (toSqrtSquare k C z) =
      tensorToRoot C.toOther.a (scaling k C) 2 (uhSquare (scaling_val k C) z) :=
  (square k C).apply_symm_apply _

omit [Fintype I] [DecidableEq I] in
/-- The substitution on the tensor product of two elements. -/
theorem toSqrtSquare_tmul (a b : UhB k C (halfParameter k)) :
    toSqrtSquare k C (Hadic.tmul k a b) = Hadic.tmul k (toSqrt k C a) (toSqrt k C b) := by
  obtain ⟨x, rfl⟩ := (equiv C (scaling k C) (scaling_val k C)).surjective a
  obtain ⟨y, rfl⟩ := (equiv C (scaling k C) (scaling_val k C)).surjective b
  refine (square k C).injective ?_
  rw [square_toSqrtSquare, uhSquare_tmul, map_mul, tensorToRoot_tensorLeg, tensorToRoot_tensorLeg,
    toSqrt_equiv, toSqrt_equiv, square_tmul, legHom_ofFormal, legHom_ofFormal]

/-- The substitution keeps the antipode. -/
theorem toSqrt_antipode {w : List I} (h : IsStandardData C.toOther (scaling k C) w)
    (a : UhB k C (halfParameter k)) :
    toSqrt k C (UhB.antipode k C (halfParameter k) a) =
      UhB.antipode k C (UhSqrt.parameter k) (toSqrt k C a) := by
  obtain ⟨x, rfl⟩ := (equiv C (scaling k C) (scaling_val k C)).surjective a
  refine (single k C).injective ?_
  rw [← equiv_antipode h, toSqrt_equiv, toSqrt_equiv, single_antipode h, single_ofFormal,
    single_ofFormal, rootAntipode_rootLeg]

/-- The substitution keeps the universal R-matrix. -/
theorem toSqrtSquare_universalRMatrix (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w})
    (h : IsStandardData C.toOther (scaling k C) w) :
    toSqrtSquare k C (UhB.universalRMatrix k C hC w) =
      UhB.rMatrixOp k C (UhSqrt.parameter k) hC w := by
  refine (square k C).injective ?_
  rw [square_toSqrtSquare, uhSquare_universalRMatrix, square_rMatrixOp hC h, coe_rootRMatrix,
    rMatrixSeries_eq, tensorToRoot_tensorMk]

/-- The ribbon element of `U_√ℏ` is the official ribbon element of `U_ℏ`. -/
theorem single_toSqrt_ribbonElement (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w})
    (h : IsStandardData C.toOther (scaling k C) w) :
    single k C (toSqrt k C (Hadic.ribbonElement k C hC w)) = ribbonUnit h := by
  have hg : toSqrt k C (UhB.rootK k C (halfParameter k) (-C.twoRho)) =
      UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho) := by
    rw [← equiv_K (scaling_val k C), toSqrt_equiv, rootK_eq_ofFormal]
  rw [← single_ribbonElement h hC, Hadic.ribbonElement,
    map_ribbonFormula (toSqrt k C) (fun n x => ?_) (toSqrtSquare k C) (fun n z => ?_)
      toSqrtSquare_tmul (toSqrt_antipode h), hg, toSqrtSquare_universalRMatrix hC w h]
  · obtain ⟨x, rfl⟩ := (equiv C (scaling k C) (scaling_val k C)).surjective x
    rw [← map_smul, toSqrt_equiv, toSqrt_equiv, ofFormal_smul, Canon.HAdic.squareParameter_X_pow]
  · refine (square k C).injective ?_
    rw [square_toSqrtSquare, map_smul, tensorToRoot_smul, Canon.HAdic.squareParameter_X_pow,
      map_smul (square k C), square_toSqrtSquare]

/-- **The ribbon element.**  The sum of formula (73) is the official ribbon element of `U_ℏ`, read
in `U_√ℏ`. -/
theorem isRibbonSum_iff {d : I → kˣ} (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w})
    (h : IsStandardData C.toOther d w) (x : RootPower C.toOther.a d 1) :
    IsRibbonSum C.toOther d w x ↔ x = rootLeg C.toOther.a d 0
      ((equiv C d h.coe_scaling).symm (Hadic.ribbonElement k C hC w)) := by
  obtain rfl : d = scaling k C := funext fun i => Units.ext (h.coe_scaling i)
  have e := single_toSqrt_ribbonElement hC w h
  refine (⟨fun hx => hx.unique (isRibbonSum_ribbonUnit h), ?_⟩ :
    IsRibbonSum C.toOther (scaling k C) w x ↔ x = ribbonUnit h).trans ?_
  · rintro rfl
    exact isRibbonSum_ribbonUnit h
  · rw [← e]
    exact Iff.of_eq (congrArg (x = ·) (single_ofFormal _))

end Ribbon

section Twist

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I} {w : List I} {h : IsStandardData C.toOther (scaling k C) w}
  {hC : C.IsFiniteType} {ι : Type} {c' c'' : ι → coreSubalgebra h}

/-- The value of an official twist form is a value of the twist form. -/
theorem isTwistFormValue_single {ε : ℤˣ} {T : coreSubalgebra h →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : Hadic.IsTwistForm k (isCoreSubalgebra h hC) c' c'' ε T) (y : coreSubalgebra h) :
    IsTwistFormValue C.toOther (scaling k C) w ε (single k C (y : U k C)) (T y) := by
  obtain ⟨Tp, Tm, huniq, -⟩ := exists_twistForms h hC
  have hT' : Hadic.IsTwistForm k (isCoreSubalgebra h hC) (coreElt h) (claspElt h) ε T := by
    have h1 := huniq c' c'' hT.1 T
    have h2 := huniq (coreElt h) (claspElt h) (isClaspPresentation h hC) T
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h2.1.2 (h1.1.1 hT)
    · exact h2.2.2 (h1.2.1 hT)
  obtain ⟨-, -, L, hL, rfl⟩ := hT'
  obtain ⟨a, ha⟩ := hL.exists_hasSum ⟨_, (isCoreSubalgebra h hC).twistElement_mem_closure k ε⟩
  obtain ⟨b, ⟨hb, hy⟩, -⟩ := (isTopologicalBasis_coreElt h).existsUnique_coord y
  have hx := single_twistElement h hC ε
  refine ⟨ribbonUnit h, if ε = 1 then (ribbonUnit h : Power k C 1) else ↑(ribbonUnit h)⁻¹,
    isRibbonSum_ribbonUnit h, ?_, h, a, b, ?_, hb, ?_, hL.hasSum_apply _ a y b ha hb hy⟩
  · split_ifs
    · rfl
    · exact ⟨Units.inv_mul _, Units.mul_inv _⟩
  · have h1 := ha.map k (single k C).toLinearMap
    simp only [map_smul, AlgEquiv.toLinearMap_apply, single_claspElt, hx] at h1
    exact h1
  · have h1 := (hy.map k (coreSubalgebra h).val.toLinearMap).map k (single k C).toLinearMap
    simp only [map_smul] at h1
    simp only [← single_coreGen h]
    exact h1

/-- **The twist forms.**  The values of the twist form are those of the official twist form of the
core subalgebra, for every presentation of the clasp element. -/
theorem isTwistFormValue_iff {ε : ℤˣ} {T : coreSubalgebra h →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : Hadic.IsTwistForm k (isCoreSubalgebra h hC) c' c'' ε T)
    (x : RootPower C.toOther.a (scaling k C) 1) (z : k⟦X⟧) :
    IsTwistFormValue C.toOther (scaling k C) w ε x z ↔
      ∃ y : coreSubalgebra h, single k C (y : U k C) = x ∧ T y = z := by
  constructor
  · intro hz
    obtain ⟨_, _, _, _, _, _, c, -, hc, hs, -⟩ := id hz
    have h1 := Hadic.HasSum.map k (V := Power k C 1) hs (single k C).symm.toLinearMap
    simp only [← single_coreGen h, map_smul, AlgEquiv.toLinearMap_apply,
      AlgEquiv.symm_apply_apply] at h1
    refine ⟨⟨_, mem_coreSubalgebra_of_hasSum h hc h1⟩, (single k C).apply_symm_apply x, ?_⟩
    refine (isTwistFormValue_single hT _).unique h.isTopologicalBasis h.isUnit_det ?_
    rwa [AlgEquiv.apply_symm_apply]
  · rintro ⟨y, rfl, rfl⟩
    exact isTwistFormValue_single hT y

/-- **The completed tensor products of twist forms.** -/
theorem isTwistTensorValue_iff {T : ℤˣ → coreSubalgebra h →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : ∀ s, Hadic.IsTwistForm k (isCoreSubalgebra h hC) c' c'' s (T s)) {n : ℕ}
    (ε : Fin n → ℤˣ) (x : RootPower C.toOther.a (scaling k C) n) (z : k⟦X⟧) :
    IsTwistTensorValue C.toOther (scaling k C) w ε x z ↔
      ∃ y : Hadic.completedPower k (coreSubalgebra h) n,
        power k C n (Hadic.completedPowerMap k n (coreSubalgebra h).val.toLinearMap y) = x ∧
          Hadic.completedPowerForm k (fun i => T (ε i)) y = z := by
  have key : ∀ y : Hadic.completedPower k (coreSubalgebra h) n,
      IsTwistTensorValue C.toOther (scaling k C) w ε (corePowerIncl h n y)
        (Hadic.completedPowerForm k (fun i => T (ε i)) y) := fun y => by
    obtain ⟨c, hc, hs, hf⟩ := hasSum_corePowerIncl h y
    refine ⟨h, c, fun i J => T (ε i) (coreElt h J), hc, hs, fun i J => ?_, hf _⟩
    rw [← single_coreGen h]
    exact isTwistFormValue_single (hT (ε i)) (coreElt h J)
  constructor
  · intro hz
    obtain ⟨y, rfl⟩ := exists_corePowerIncl_eq h (hz.mem h)
    exact ⟨y, rfl, (key y).unique h.isTopologicalBasis h.isUnit_det hz⟩
  · rintro ⟨y, rfl, rfl⟩
    exact key y

end Twist

end Published3.Links.FormalTwistForm
