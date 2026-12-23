import Canon.Lemmas.QuiverSeries.RibbonSkein.Coordinates
import Canon.Lemmas.QuiverSeries.RibbonSkein.CrossState
import Canon.Lemmas.Tangle.Ribbon.Valuation

/-!
# Coordinates describe the states of three cables

For a symmetric power `V` coordinates give a morphism from `V` to three cables one of which is
downward, and the crossings of these cables act on it as `coordStep` does on coordinates.
-/

open CategoryTheory MonoidalCategory BraidedCategory Finset

namespace QuiverSeries.RibbonSkein

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] {K : Type w} [Field K]
  [Linear K C] [MonoidalLinear K C] {θ : 𝟭 C ≅ 𝟭 C} {X : C} {q a : K} {j : ℕ}

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The cup state is additive. -/
theorem cupState_sum {S S' : C} [ExactPairing S S'] {ι : Type*} (s : Finset ι)
    (g : ι → (S ⊗ S ⟶ S ⊗ S)) :
    cupState S S' (∑ i ∈ s, g i) = ∑ i ∈ s, cupState S S' (g i) := by
  simp [cupState, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The cup state is homogeneous. -/
theorem cupState_smul {S S' : C} [ExactPairing S S'] (c : K) (g : S ⊗ S ⟶ S ⊗ S) :
    cupState S S' (c • g) = c • cupState S S' g := by
  simp [cupState]

/-- The combination of the negative webs with given coordinates. -/
def webSum (V : SymPowerData X q j) (c : ℕ → ℕ → K) : V.obj ⊗ V.obj ⟶ V.obj ⊗ V.obj :=
  ∑ i ∈ range (j + 1), c j i • negWeb V i

/-- The combination of the positive webs with given coordinates. -/
def posSum (V : SymPowerData X q j) (c : ℕ → ℕ → K) : V.obj ⊗ V.obj ⟶ V.obj ⊗ V.obj :=
  ∑ i ∈ range (j + 1), c j i • posWeb V i

/-- Two cables and the dual cable as three signed cables. -/
def signObj (S : C) (w : Bool × Bool × Bool) : C :=
  TangleB.RibbonCat.valuationObj S w.1 ⊗
    (TangleB.RibbonCat.valuationObj S w.2.1 ⊗ TangleB.RibbonCat.valuationObj S w.2.2)

/-- A state of three signed cables over one cable. -/
abbrev TriState (S : C) : Type v := Σ w : Bool × Bool × Bool, (S ⟶ signObj S w)

/-- A crossing of the first two (`s = false`) or the last two (`s = true`) of three cables. -/
def triCross (S : C) : Bool → Bool → TriState S → TriState S
  | false, sgn, ⟨(b, c, d), m⟩ => ⟨(c, b, d), m ≫ crossLeft sgn _ _ _⟩
  | true, sgn, ⟨(b, c, d), m⟩ => ⟨(b, d, c), m ≫ _ ◁ crossing sgn _ _⟩

/-- The state of coordinates. -/
def triState (V : SymPowerData X q j) : Fin 3 × (ℕ → ℕ → K) → TriState V.obj
  | (2, c) => ⟨(true, true, false), cupState V.obj (V.objᘁ : C) (webSum V c)⟩
  | (1, c) => ⟨(true, false, true),
      cupState V.obj (V.objᘁ : C) (webSum V c) ≫ V.obj ◁ crossing true V.obj (V.objᘁ : C)⟩
  | (0, c) => ⟨(false, true, true),
      cupState V.obj (V.objᘁ : C) (webSum V c) ≫ V.obj ◁ crossing true V.obj (V.objᘁ : C) ≫
        crossLeft true V.obj (V.objᘁ : C) V.obj⟩

variable (hX : IsHeckeObject θ X q a) (V : SymPowerData X q j)
include hX

omit [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] hX in
/-- A sum over parts regrouped by what is left. -/
theorem sum_expandCoord (f : ℕ → (V.obj ⊗ V.obj ⟶ V.obj ⊗ V.obj)) (p : K) (c : ℕ → ℕ → K) :
    ∑ i ∈ range (j + 1), c j i •
        ∑ u ∈ range (i + 1), crossCoeff p i i u • f (i - u) =
      ∑ h ∈ range (j + 1), expandCoord p c j h • f h := by
  simp only [Finset.smul_sum, smul_smul, expandCoord, Finset.sum_smul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.1 - x.2, x.2⟩) (fun x => ⟨x.1 + x.2, x.2⟩)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  all_goals
    obtain ⟨h, u⟩ := x
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
  · omega
  · omega
  · refine Sigma.ext (by dsimp only; omega) HEq.rfl
  · refine Sigma.ext (by dsimp only; omega) HEq.rfl
  · rw [show h - u + u = h by omega, mul_comm]

/-- Positive webs in negative ones. -/
theorem IsHeckeObject.posSum_eq (c : ℕ → ℕ → K) :
    posSum V c = webSum V (expandCoord q c) := by
  simp only [posSum, webSum]
  rw [← sum_expandCoord V (negWeb V)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [hX.posWeb_eq_sum V (Nat.lt_succ_iff.1 (mem_range.1 hi))]

/-- Negative webs in positive ones. -/
theorem IsHeckeObject.webSum_eq (c : ℕ → ℕ → K) :
    webSum V c = posSum V (expandCoord q⁻¹ c) := by
  simp only [posSum, webSum]
  rw [← sum_expandCoord V (posWeb V)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [hX.negWeb_eq_sum V (Nat.lt_succ_iff.1 (mem_range.1 hi))]

/-- The positive crossing on coordinates. -/
theorem IsHeckeObject.webSum_comp_crossing_true (c : ℕ → ℕ → K) :
    webSum V c ≫ crossing true V.obj V.obj = webSum V (mulPosCoord q c) := by
  rw [mulPosCoord, ← hX.posSum_eq V, webSum, posSum, Preadditive.sum_comp,
    ← Finset.sum_range_reflect (fun h => swapCoord q c j h • posWeb V h) (j + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp only [crossing, if_true, Linear.smul_comp, hX.negWeb_comp_braiding V (show i ≤ j by omega),
    smul_smul, swapCoord, show j + 1 - 1 - i = j - i by omega, show j - (j - i) = i by omega,
    mul_comm]

/-- The negative crossing on coordinates. -/
theorem IsHeckeObject.webSum_comp_crossing_false (c : ℕ → ℕ → K) :
    webSum V c ≫ crossing false V.obj V.obj = webSum V (mulNegCoord q c) := by
  rw [hX.webSum_eq V c, mulNegCoord, webSum, posSum, Preadditive.sum_comp,
    ← Finset.sum_range_reflect (fun h => swapCoord q⁻¹ _ j h • negWeb V h) (j + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp only [crossing, Bool.false_eq_true, if_false, Linear.smul_comp,
    hX.posWeb_comp_braiding_inv V (show i ≤ j by omega), smul_smul, swapCoord,
    show j + 1 - 1 - i = j - i by omega, show j - (j - i) = i by omega, inv_pow, mul_comm]

variable [IsIdempotentComplete C]

/-- The negative double crossing with the downward cable on coordinates. -/
theorem IsHeckeObject.cupState_turnNeg (c : ℕ → ℕ → K) :
    cupState V.obj (V.objᘁ : C) (webSum V c) ≫ V.obj ◁ crossing false V.obj (V.objᘁ : C) =
      cupState V.obj (V.objᘁ : C) (webSum V (turnNegCoord q a c)) ≫
        V.obj ◁ crossing true V.obj (V.objᘁ : C) := by
  rw [turnNegCoord, ← hX.posSum_eq V, webSum, posSum]
  simp only [cupState_sum, cupState_smul, Preadditive.sum_comp, Linear.smul_comp, crossing,
    Bool.false_eq_true, if_false, if_true]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hX.cupState_negWeb_turn V (Nat.lt_succ_iff.1 (mem_range.1 hi)), smul_smul, mul_comm]

/-- The positive double crossing with the downward cable on coordinates. -/
theorem IsHeckeObject.cupState_turnPos (c : ℕ → ℕ → K) :
    cupState V.obj (V.objᘁ : C) (webSum V c) ≫ V.obj ◁ crossing true V.obj (V.objᘁ : C) ≫
        V.obj ◁ crossing true (V.objᘁ : C) V.obj =
      cupState V.obj (V.objᘁ : C) (webSum V (turnPosCoord q a c)) := by
  rw [hX.webSum_eq V c, webSum, posSum]
  simp only [cupState_sum, cupState_smul, Preadditive.sum_comp, Linear.smul_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := congrArg (· ≫ V.obj ◁ crossing true (V.objᘁ : C) V.obj)
    (hX.cupState_negWeb_turn V (Nat.lt_succ_iff.1 (mem_range.1 hi)))
  simp only [Category.assoc, Linear.smul_comp] at h
  rw [show V.obj ◁ (β_ (V.objᘁ : C) V.obj).inv ≫ V.obj ◁ crossing true (V.objᘁ : C) V.obj = 𝟙 _
    from whiskerLeft_crossing_comp false V.obj V.obj (V.objᘁ : C), Category.comp_id] at h
  have hne := hX.twistFactor_ne_zero
  rw [show cupState V.obj (V.objᘁ : C) (posWeb V i) ≫ V.obj ◁ crossing true V.obj (V.objᘁ : C) ≫
      V.obj ◁ crossing true (V.objᘁ : C) V.obj =
      ((twistFactor q a i / twistFactor q a j) ^ 2) •
        cupState V.obj (V.objᘁ : C) (negWeb V i) by
    have hr : (twistFactor q a i / twistFactor q a j) ^ 2 *
        (twistFactor q a j / twistFactor q a i) ^ 2 = 1 := by
      have := hne i; have := hne j
      field_simp
    rw [h, smul_smul, hr, one_smul]
    rfl, smul_smul, turnPosCoord, mul_comm]

/-- **Coordinates follow the crossings.** -/
theorem IsHeckeObject.triCross_triState (s sgn : Bool) (p : Fin 3 × (ℕ → ℕ → K)) :
    triCross V.obj s sgn (triState V p) = triState V (coordStep q a s sgn p) := by
  have hS : ∀ sgn c, cupState V.obj (V.objᘁ : C) (webSum V c) ≫
      crossLeft sgn V.obj V.obj (V.objᘁ : C) =
      cupState V.obj (V.objᘁ : C) (webSum V c ≫ crossing sgn V.obj V.obj) :=
    fun sgn c => (cupState_comp_crossing sgn _).symm
  obtain ⟨p, c⟩ := p
  fin_cases p <;> cases s <;> cases sgn <;> refine congrArg (Sigma.mk _) ?_
  · show (_ ≫ _ ≫ _) ≫ crossLeft false _ _ _ = _
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
      (crossLeft_comp_crossLeft true V.obj (V.objᘁ : C) V.obj)).trans (Category.comp_id _))
  · show (_ ≫ _ ≫ _) ≫ crossLeft true (V.objᘁ : C) V.obj V.obj = _
    simp only [Category.assoc]
    rw [cupState_crossLeft_pos (h := webSum V (turnPosCoord q a (mulNegCoord q c))) (by
      rw [hX.webSum_comp_crossing_false V, hX.cupState_turnPos V]),
      hX.webSum_comp_crossing_true V]
    rfl
  · show (_ ≫ _ ≫ _) ≫ ((V.objᘁ : C) ◁ crossing false V.obj V.obj) = _
    simp only [Category.assoc]
    rw [cupState_crossRight, hX.webSum_comp_crossing_false V]
    rfl
  · show (_ ≫ _ ≫ _) ≫ ((V.objᘁ : C) ◁ crossing true V.obj V.obj) = _
    simp only [Category.assoc]
    rw [cupState_crossRight, hX.webSum_comp_crossing_true V]
    rfl
  · refine (Category.assoc _ _ _).trans ((cupState_crossLeft_neg
      (h := webSum V (turnNegCoord q a (mulNegCoord q c))) (by
      rw [hX.webSum_comp_crossing_false V, hX.cupState_turnNeg V])).trans ?_)
    rw [hX.webSum_comp_crossing_true V]
    rfl
  · exact Category.assoc _ _ _
  · show (_ ≫ _) ≫ (_ ◁ crossing false _ _) = _
    rw [Category.assoc]
    exact (congrArg (_ ≫ ·) (whiskerLeft_crossing_comp true V.obj V.obj (V.objᘁ : C))).trans
      (Category.comp_id _)
  · show (_ ≫ _) ≫ (_ ◁ crossing true _ _) = _
    rw [Category.assoc]
    exact hX.cupState_turnPos V c
  · exact (hS false c).trans (by rw [hX.webSum_comp_crossing_false V])
  · exact (hS true c).trans (by rw [hX.webSum_comp_crossing_true V])
  · exact hX.cupState_turnNeg V c
  · rfl

end QuiverSeries.RibbonSkein
