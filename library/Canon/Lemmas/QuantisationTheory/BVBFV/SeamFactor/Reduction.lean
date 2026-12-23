/-
The fibre integral of a pairing along a seam from its cancelled contraction.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamPairingUnique
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Restriction
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Strip

/-!
# The fibre integral of a pairing along a seam

The quadratic function of the seam is the sum over the divisions of a list of the bilinear form
that pairs a residual coordinate of the first piece with one of the second.  A pairing along the
seam whose contraction, with the pairs of this form cancelled, vanishes on long lists of residual
coordinates is therefore the exponential of the quadratic function times a factor of the kind for
which the fibre integral exists.

## Main definitions

* `QuantisationTheory.BVBFV.seamCross`: the bilinear form.
* `QuantisationTheory.BVBFV.residualSide`: the piece and coordinate of a residual coordinate.

## Main results

* `QuantisationTheory.BVBFV.pairSum_seamCross`
* `QuantisationTheory.BVBFV.exists_factor_of_stripped`
* `QuantisationTheory.BVBFV.exists_isResidualPushforward_of_stripped`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u v w

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section General

variable {W : GradedSpace.{u}} {W₁ W₂ : GradedSpace.{v}} {R : Type w} [CommRing R]

/-- The sum vanishes on a list when the function does on pairs of lists of this length. -/
theorem pairSum_eq_zero (L₁ : GradedMap W W₁ 0) (L₂ : GradedMap W W₂ 0) {l : List W.Point}
    {w : List W₁.Point → List W₂.Point → R}
    (h : ∀ a c, a.length + c.length = l.length → w a c = 0) : pairSum L₁ L₂ w l = 0 := by
  induction l generalizing w with
  | nil => exact (pairSum_nil L₁ L₂ w).trans (h [] [] rfl)
  | cons x l ih =>
    rw [pairSum_cons]
    refine add_eq_zero_iff_eq_neg.2 (Eq.trans (List.sum_eq_zero fun r hr => ?_)
      (neg_eq_zero.2 (List.sum_eq_zero fun r hr => ?_)).symm) <;>
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hr
    · exact ih fun a c hac => h _ _ (by simp [← hac]; omega)
    · exact ih fun a c hac => by rw [h _ _ (by simp [← hac]; omega), mul_zero]

variable [Algebra ℝ R]

/-- A functional of one entry that is linear in it is formal. -/
theorem linearPart_mem {V : GradedSpace.{v}} {φ : V.Point → R}
    (hadd : ∀ i (x x' : V.space i), φ ⟨i, x + x'⟩ = φ ⟨i, x⟩ + φ ⟨i, x'⟩)
    (hsmul : ∀ i (r : ℝ) (x : V.space i), φ ⟨i, r • x⟩ = r • φ ⟨i, x⟩) :
    linearPart φ ∈ formalFunctionals V R := by
  refine ⟨fun pre post i x x' => ?_, fun pre post i r x => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨z, _ | ⟨z', pre⟩⟩ <;> rcases post with _ | ⟨z'', post⟩ <;>
      simp [linearPart, hadd]
  · rcases pre with _ | ⟨z, _ | ⟨z', pre⟩⟩ <;> rcases post with _ | ⟨z'', post⟩ <;>
      simp [linearPart, hsmul]
  · rcases pre with _ | ⟨z, _ | ⟨z', pre⟩⟩ <;> simp [linearPart]

end General

section CouplingForm

/-- A constant coefficient is additive. -/
theorem constantCoefficient_add (r r' : ℝ) (e : ℤ) :
    constantCoefficient (Complex.I * ((r + r' : ℝ) : ℂ)) e =
      constantCoefficient (Complex.I * (r : ℂ)) e +
        constantCoefficient (Complex.I * (r' : ℂ)) e := by
  simp only [constantCoefficient, hbarMonomial, Complex.ofReal_add, mul_add, map_add, add_mul]

/-- A constant coefficient is homogeneous. -/
theorem constantCoefficient_mul_real (c r : ℝ) (e : ℤ) :
    constantCoefficient (Complex.I * ((c * r : ℝ) : ℂ)) e =
      c • constantCoefficient (Complex.I * (r : ℂ)) e := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply, constantCoefficient, constantCoefficient,
    ← map_mul]
  refine congrArg _ ?_
  rw [show algebraMap ℝ (LaurentPolynomial ℂ) c = LaurentPolynomial.C (c : ℂ) from rfl,
    hbarMonomial, hbarMonomial, ← mul_assoc, ← map_mul, Complex.ofReal_mul, mul_left_comm]

variable {n : ℕ} {N₁ N₂ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁] [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂] {part₁ : Set N₁} {part₂ : Set N₂} {ι ρ₁ ρ₂ : Type} {deg₁ : ρ₁ → ℕ}
  {deg₂ : ρ₂ → ℕ}

/-- The bilinear form `(i/ħ) m` between the residual coordinates of two pieces. -/
def couplingForm (m : Bool × ι × ρ₁ → Bool × ι × ρ₂ → ℝ)
    (y : (compositeSpace n N₁ ι ρ₁ part₁ deg₁).Point)
    (z : (compositeSpace n N₂ ι ρ₂ part₂ deg₂).Point) : StateRing :=
  match y, z with
  | ⟨Sum.inl y, x⟩, ⟨Sum.inl z, x'⟩ =>
      constantCoefficient (Complex.I * ((show ℝ from x) * (show ℝ from x') * m y z : ℝ)) (-1)
  | _, _ => 0

/-- The form with its entries in the other order. -/
theorem couplingForm_swap (m : Bool × ι × ρ₁ → Bool × ι × ρ₂ → ℝ)
    (y : (compositeSpace n N₁ ι ρ₁ part₁ deg₁).Point)
    (z : (compositeSpace n N₂ ι ρ₂ part₂ deg₂).Point) :
    couplingForm m y z = couplingForm (fun z y => m y z) z y := by
  obtain ⟨y | y, v⟩ := y <;> obtain ⟨z | z, w⟩ := z <;> try rfl
  change ℝ at v w
  exact congrArg (fun t : ℝ => constantCoefficient (Complex.I * (t * m y z : ℝ)) (-1))
    (mul_comm v w)

/-- The form is linear in its first entry. -/
theorem linearPart_couplingForm_mem (m : Bool × ι × ρ₁ → Bool × ι × ρ₂ → ℝ)
    (z : (compositeSpace n N₂ ι ρ₂ part₂ deg₂).Point) :
    linearPart (fun y => couplingForm m y z) ∈
      formalFunctionals (compositeSpace n N₁ ι ρ₁ part₁ deg₁) StateRing := by
  refine linearPart_mem (fun i x x' => ?_) fun i r x => ?_ <;> rcases i with i | i <;>
    obtain ⟨z | z, w⟩ := z
  · change ℝ at x x' w
    refine Eq.trans ?_ (constantCoefficient_add _ _ _)
    rw [← add_mul, ← add_mul]
    rfl
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · change ℝ at x w
    refine Eq.trans ?_ (constantCoefficient_mul_real _ _ _)
    rw [← mul_assoc, ← mul_assoc]
    rfl
  · exact (smul_zero _).symm
  · exact (smul_zero _).symm
  · exact (smul_zero _).symm

/-- The form gives a function formal in each list. -/
theorem isBiformal_pairEntries_couplingForm (m : Bool × ι × ρ₁ → Bool × ι × ρ₂ → ℝ) :
    IsBiformal (pairEntries (W₁ := compositeSpace n N₁ ι ρ₁ part₁ deg₁)
      (W₂ := compositeSpace n N₂ ι ρ₂ part₂ deg₂) (couplingForm m)) := by
  refine ⟨fun c => ?_, fun a => ?_⟩
  · rcases c with _ | ⟨z, _ | ⟨z', c⟩⟩
    · exact linearPart_mem (fun _ _ _ => (add_zero _).symm) fun _ _ _ => (smul_zero _).symm
    · exact linearPart_couplingForm_mem m z
    · exact linearPart_mem (fun _ _ _ => (add_zero _).symm) fun _ _ _ => (smul_zero _).symm
  · rcases a with _ | ⟨y, _ | ⟨y', a⟩⟩
    · exact zero_mem _
    · have h := linearPart_couplingForm_mem (part₁ := part₂) (deg₁ := deg₂) (fun z y => m y z) y
      simp only [← couplingForm_swap] at h
      exact h
    · exact zero_mem _

end CouplingForm

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {ι : Type}

/-- The bilinear form of the seam between residual coordinates of the two pieces. -/
def seamCross : (c₁.gaugeData.variables ι).Point → (c₂.gaugeData.variables ι).Point → StateRing :=
  couplingForm fun y z =>
    seamMatrix G c₁ c₂ (y.1, y.2.1, Sum.inl y.2.2) (z.1, z.2.1, Sum.inr z.2.2)

/-- The piece and the coordinate of a residual coordinate of the glued variables. -/
def residualSide (x : (gluedVariables c₁ c₂ G ι).Point) :
    (c₁.gaugeData.variables ι).Point ⊕ (c₂.gaugeData.variables ι).Point :=
  match x with
  | ⟨Sum.inl (a, i, Sum.inl r), v⟩ => Sum.inl ⟨Sum.inl (a, i, r), v⟩
  | ⟨Sum.inl (a, i, Sum.inr r), v⟩ => Sum.inr ⟨Sum.inl (a, i, r), v⟩
  | ⟨Sum.inr (inA, I, q), _⟩ => Sum.inl ⟨Sum.inr (inA, I, q),
      (0 : sideForms n P₁.N (bif inA then P₁.aPart else P₁.aPartᶜ) q)⟩

/-- A residual coordinate has one image. -/
theorem hasImage_residualSide (y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) (v : ℝ) :
    HasImage (leftVariable G c₁ c₂ ι) (rightVariable G c₁ c₂ ι) ⟨Sum.inl y, v⟩
      (residualSide G c₁ c₂ ⟨Sum.inl y, v⟩) := by
  obtain ⟨a, i, r | r⟩ := y <;> exact ⟨rfl, rfl⟩

/-- A real sign moves out of a constant coefficient. -/
theorem constantCoefficient_sign (u : ℤˣ) (r : ℝ) (e : ℤ) :
    constantCoefficient (Complex.I * (((u : ℤ) : ℝ) * r : ℝ)) e =
      ((u : ℤ) : StateRing) * constantCoefficient (Complex.I * (r : ℝ)) e := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [constantCoefficient, hbarMonomial]

/-- The form of the seam does not pair two coordinates of the same piece. -/
theorem seamMatrix_same (a a' : Bool) (i i' : ι) :
    (∀ r r', seamMatrix G c₁ c₂ (a, i, Sum.inl r) (a', i', Sum.inl r') = 0) ∧
      ∀ r r', seamMatrix G c₁ c₂ (a, i, Sum.inr r) (a', i', Sum.inr r') = 0 := by
  refine ⟨fun r r' => ?_, fun r r' => ?_⟩ <;>
  · unfold seamMatrix
    split_ifs
    · have h0 : ∀ p q g h (v : P₂.cohomologyB q) (w : P₁.cohomologyA p),
          G.classSeamPairing p q (compB P₂ g q 0) w = 0 ∧
            G.classSeamPairing p q v (compA P₁ h p 0) = 0 := fun p q g h v w =>
        ⟨by rw [map_zero, map_zero]; rfl, by rw [map_zero, map_zero]⟩
      rw [BoundaryGluing.seamBilin_apply,
        G.seamLinear_eq_zero fun p q _ _ _ => by
          first | exact (h0 p q _ 0 0 _).1 | exact (h0 p q 0 _ _ 0).2,
        G.seamLinear_eq_zero fun p q _ _ _ => by
          first | exact (h0 p q _ 0 0 _).1 | exact (h0 p q 0 _ _ 0).2, mul_zero, add_zero]
    · rfl

/-- The form of the seam is graded symmetric in coordinates. -/
theorem seamMatrix_symm (y y' : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) :
    seamMatrix G c₁ c₂ y y' =
      koszulSign ℝ (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y)
          (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y') *
        seamMatrix G c₁ c₂ y' y := by
  obtain ⟨a, i, r⟩ := y
  obtain ⟨a', i', r'⟩ := y'
  unfold seamMatrix
  by_cases h : i = i'
  · subst h
    rw [if_pos rfl, if_pos rfl, G.seamBilin_symm,
      pairVector_degree c₁ c₂ i (a, r), pairVector_degree c₁ c₂ i (a', r')]
  · rw [if_neg h, if_neg (fun e => h e.symm), mul_zero]

/-- The form has degree zero in the parity. -/
theorem isParityZero_seamCross : IsParityZero (seamCross G c₁ c₂ (ι := ι)) := by
  rintro ⟨y | y, x⟩ ⟨z | z, x'⟩ b <;> try simp [seamCross, couplingForm]
  obtain ⟨a, i, r⟩ := y
  obtain ⟨a', i', r'⟩ := z
  by_cases hS : seamMatrix G c₁ c₂ (a, i, Sum.inl r) (a', i', Sum.inr r') = 0
  · simp [hS, constantCoefficient, hbarMonomial]
  · have hS' : G.seamBilin _ _ (pairVector c₁ c₂ (a, Sum.inl r)).2
        (pairVector c₁ c₂ (a', Sum.inr r')).2 ≠ 0 := fun h0 => hS (by simp [seamMatrix, h0])
    have hdeg := G.add_eq_zero_of_seamBilin_ne_zero hS'
    rw [← pairVector_degree c₁ c₂ i, ← pairVector_degree c₁ c₂ i'] at hdeg
    change _ + coordinateDegree c₂.gaugeData.deg (a', i', r') = 0 at hdeg
    refine congrArg (· * _) ?_
    rw [show (c₂.gaugeData.variables ι).degree (Sum.inl (a', i', r')) =
      coordinateDegree c₂.gaugeData.deg (a', i', r') from rfl,
      show (c₁.gaugeData.variables ι).degree (Sum.inl (a, i, r)) =
      coordinateDegree c₁.gaugeData.deg (a, i, r) from rfl,
      eq_neg_of_add_eq_zero_right hdeg, koszulSign, koszulSign, mul_neg, Int.negOnePow_neg]
    rfl

/-- A boundary field on the first side is not paired. -/
@[simp]
theorem seamCross_inr_left {j : Bool × { I : List ι // I ≠ [] } × ℕ}
    (x : (c₁.gaugeData.variables ι).space (Sum.inr j)) (z : (c₂.gaugeData.variables ι).Point) :
    seamCross G c₁ c₂ ⟨Sum.inr j, x⟩ z = 0 := rfl

/-- A boundary field on the second side is not paired. -/
@[simp]
theorem seamCross_inr_right (y : (c₁.gaugeData.variables ι).Point)
    {j : Bool × { I : List ι // I ≠ [] } × ℕ} (x : (c₂.gaugeData.variables ι).space (Sum.inr j)) :
    seamCross G c₁ c₂ y ⟨Sum.inr j, x⟩ = 0 := by
  obtain ⟨y | y, v⟩ := y <;> rfl

/-- **The quadratic function of the seam as a sum over divisions.** -/
theorem pairSum_seamCross :
    pairSum (leftVariable G c₁ c₂ ι) (rightVariable G c₁ c₂ ι)
        (pairEntries (seamCross G c₁ c₂)) =
      seamQuadratic G c₁ c₂ := by
  funext l
  by_cases hl : l.length = 2
  · obtain ⟨x, x', rfl⟩ := List.length_eq_two.1 hl
    simp only [pairSum_cons, pairSum_nil]
    rcases x with ⟨⟨a, i, r | r⟩ | ⟨_ | _, I, q⟩, v⟩ <;>
      rcases x' with ⟨⟨a', i', r' | r'⟩ | ⟨_ | _, I', q'⟩, v'⟩ <;>
      simp only [GradedMap.apply, leftVariable, rightVariable, restrictVariableLeft,
        restrictVariableRight, pairEntries, linearPart, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, seamCross_inr_left, seamCross_inr_right, add_zero, zero_add, mul_zero,
        seamQuadratic] <;>
      try (first | rfl |
        simp only [seamCross, (seamMatrix_same G c₁ c₂ a a' i i').1,
          (seamMatrix_same G c₁ c₂ a a' i i').2, mul_zero, Complex.ofReal_zero,
          constantCoefficient, hbarMonomial, map_zero, zero_mul])
    · simp only [GradedSpace.listDegree, List.map_nil, List.sum_nil, koszulSign_zero_right,
        one_mul]
      rfl
    · rw [seamMatrix_symm G c₁ c₂ (a, i, Sum.inr r) (a', i', Sum.inl r')]
      simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, koszulSign]
      refine (constantCoefficient_sign _ _ (-1)).symm.trans ?_
      refine congrArg (fun r : ℝ => constantCoefficient (Complex.I * (r : ℂ)) (-1)) ?_
      change ℝ at v v'
      exact Eq.trans (congrArg (_ * ·) (congrArg (· * _) (mul_comm (v' : ℝ) v)))
        (mul_left_comm _ _ _)
  · rw [seamQuadratic_eq_zero G c₁ c₂ hl]
    refine pairSum_eq_zero _ _ fun a c hac => ?_
    rcases a with _ | ⟨y, _ | ⟨y', a⟩⟩
    · rfl
    · rcases c with _ | ⟨z, _ | ⟨z', c⟩⟩
      · rfl
      · exact absurd hac.symm (by simpa using hl)
      · rfl
    · rfl

/-- The bilinear form gives a function formal in each list. -/
theorem isBiformal_pairEntries_seamCross :
    IsBiformal (pairEntries (seamCross G c₁ c₂ (ι := ι))) :=
  isBiformal_pairEntries_couplingForm _

/-- The sum over divisions of a contraction formal in each list is the pairing along the seam. -/
theorem eq_pairSum_of_isCompositeSeamPairing [Fintype ι]
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : IsBiformal w) (hc : ∀ a c, IsCompositeSeamContraction G f₁ f₂ a c (w a c))
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G f₁ f₂ F) :
    F = pairSum (leftVariable G c₁ c₂ ι) (rightVariable G c₁ c₂ ι) w := by
  classical
  refine hF.eq ⟨pairSum_mem hw, fun x => ((leftVariable G c₁ c₂ ι).apply x).head?,
    fun x => ((rightVariable G c₁ c₂ ι).apply x).head?, isVariableRestriction_variables G,
    fun l => ⟨fun s t => comap (leftVariable G c₁ c₂ ι)
      (fun a => comap (rightVariable G c₁ c₂ ι) (w a) t) s, fun s _ h => ?_, fun s _ h => ?_,
      rfl⟩⟩
  · dsimp only
    rw [comap_eq_ite_filterMap _ _ (fun x => (apply_toList G x).1), if_pos h.1,
      comap_eq_ite_filterMap _ _ (fun x => (apply_toList G x).2), if_pos h.2]
    exact hc _ _
  · dsimp only
    rw [comap_eq_ite_filterMap _ _ (fun x => (apply_toList G x).1)]
    split_ifs with h₁
    · rw [comap_eq_ite_filterMap _ _ (fun x => (apply_toList G x).2),
        if_neg fun h₂ => h ⟨h₁, h₂⟩]
    · rfl

/-- **A pairing along the seam is the exponential of the quadratic function times a factor**
without quadratic part at order zero and vanishing at each order on long lists of residual
coordinates, when the contraction with the pairs of the seam cancelled does so. -/
theorem exists_factor_of_stripped [Fintype ι]
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : IsBiformal w) (hc : ∀ a c, IsCompositeSeamContraction G f₁ f₂ a c (w a c))
    (htwo : ∀ y y', PowerSeries.coeff 0 (strippedAll (seamCross G c₁ c₂)
      ([residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y'].map (residualSide G c₁ c₂))
        w [] []) = 0)
    (hlong : ∀ a b (K : ℕ), ∃ N : ℕ,
      ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ), N < res.length →
        PowerSeries.coeff K (strippedAll (seamCross G c₁ c₂)
          ((res.map (residualEntry G c₁ c₂)).map (residualSide G c₁ c₂)) w a b) = 0)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G f₁ f₂ F) :
    ∃ R, R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing ∧
      F = mul (exp (seamQuadratic G c₁ c₂)) R ∧
      (∀ y y', PowerSeries.coeff 0
        (R [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y']) = 0) ∧
      ∀ (l : List (gluedVariables c₁ c₂ G ι).Point) (K : ℕ), ∃ N : ℕ,
        ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ), N < res.length →
          PowerSeries.coeff K (R (res.map (residualEntry G c₁ c₂) ++ l)) = 0 := by
  set L₁ := leftVariable G c₁ c₂ ι
  set L₂ := rightVariable G c₁ c₂ ι
  set Q := seamQuadratic G c₁ c₂ (ι := ι) with hQdef
  have hQ : pairSum L₁ L₂ (pairEntries (seamCross G c₁ c₂)) = Q := pairSum_seamCross G c₁ c₂
  have hS := isParityZero_seamCross G c₁ c₂ (ι := ι)
  have hFw := eq_pairSum_of_isCompositeSeamPairing G c₁ c₂ hw hc hF
  have hQe : ∀ b, twist b Q = Q := twist_seamQuadratic G
  have hQn : ∀ b, twist b (-Q) = -Q := fun b => by
    funext l
    have h := congrFun (hQe b) l
    simp only [twist, Pi.neg_apply, mul_neg] at h ⊢
    rw [h]
  have hQmem : Q ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing :=
    hQ ▸ pairSum_mem (isBiformal_pairEntries_seamCross G c₁ c₂)
  refine ⟨mul (exp (-Q)) F, mul_mem (exp_mem (neg_mem hQmem)) hF.1, ?_, fun y y' => ?_,
    fun l K => ?_⟩
  · have hexp : exp (0 : List (gluedVariables c₁ c₂ G ι).Point → StateRing) = one := by
      refine (eq_exp (fun b => by funext l; simp [twist]) (by simp [one]) fun x l => ?_).symm
      rw [show insertion x (0 : List (gluedVariables c₁ c₂ G ι).Point → StateRing) = 0 from rfl,
        zero_mul']
      simp [one]
    rw [← mul_assoc', ← exp_add hQe hQn, add_neg_cancel, hexp, one_mul']
  · rw [hFw, ← hQ, ← List.append_nil [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y'],
      mul_exp_neg_pairSum_append L₁ L₂ hS (residualSide G c₁ c₂) _ ?_, mul_nil, exp_nil, one_mul,
      pairSum_nil]
    · exact htwo y y'
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact hasImage_residualSide G c₁ c₂ _ _
  · obtain ⟨N, hN⟩ := exists_bound_coeff_mul_exp_neg_pairSum L₁ L₂ hS w (residualSide G c₁ c₂)
      (fun x => ∃ y, x = residualEntry G c₁ c₂ y)
      (by rintro _ ⟨y, rfl⟩; exact hasImage_residualSide G c₁ c₂ _ _)
      (fun a b K => by
        obtain ⟨N, hN⟩ := hlong a b K
        refine ⟨N, fun res hres hlen => ?_⟩
        obtain ⟨ys, rfl⟩ : ∃ ys : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ),
            res = ys.map (residualEntry G c₁ c₂) := by
          clear hlen hN
          induction res with
          | nil => exact ⟨[], rfl⟩
          | cons x res ih =>
            obtain ⟨y, rfl⟩ := hres x (List.mem_cons_self ..)
            obtain ⟨ys, hys⟩ := ih fun z hz => hres z (List.mem_cons_of_mem _ hz)
            exact ⟨y :: ys, by rw [hys, List.map_cons]⟩
        exact hN ys (by simpa using hlen)) l K
    refine ⟨N, fun res hlen => ?_⟩
    rw [hFw, ← hQ]
    refine hN _ (fun x hx => ?_) (by simpa using hlen)
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, rfl⟩

/-- **The fibre integral of a pairing along the seam exists** when the contraction with the pairs
of the seam cancelled vanishes at order zero on two residual coordinates and at every order on
long lists of them. -/
theorem exists_isResidualPushforward_of_stripped [Fintype ι]
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : IsBiformal w) (hc : ∀ a c, IsCompositeSeamContraction G f₁ f₂ a c (w a c))
    (htwo : ∀ y y', PowerSeries.coeff 0 (strippedAll (seamCross G c₁ c₂)
      ([residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y'].map (residualSide G c₁ c₂))
        w [] []) = 0)
    (hlong : ∀ a b (K : ℕ), ∃ N : ℕ,
      ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ), N < res.length →
        PowerSeries.coeff K (strippedAll (seamCross G c₁ c₂)
          ((res.map (residualEntry G c₁ c₂)).map (residualSide G c₁ c₂)) w a b) = 0)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G f₁ f₂ F) :
    ∃ Ψ₀, IsResidualPushforward G c₁ c₂ c F Ψ₀ := by
  obtain ⟨R, hR, hFR, hR₂, hRb⟩ := exists_factor_of_stripped G c₁ c₂ hw hc htwo hlong hF
  exact exists_isResidualPushforward_of_factor G c₁ c₂ c hR hFR hR₂ hRb

end QuantisationTheory.BVBFV
