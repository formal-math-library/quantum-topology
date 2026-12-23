import Canon.Topology.Knot.Braid.Group
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

namespace ConfigBraid

open BraidGroup

/-- The relation on injective maps `Fin n → ℂ` identifying `f` with `f ∘ s` for a permutation
`s`. Ours: the presentation of `N_n = M_n / Σ_n` as a quotient.
See more: González-Meneses, Basic results on braid groups, §1.1, p. 5, where `N_n` is the quotient
of the ordered configuration space `M_n` by the action of the symmetric group. -/
def UConfRel (n : ℕ) (p q : {f : Fin n → ℂ // Function.Injective f}) : Prop :=
  ∃ s : Equiv.Perm (Fin n), q.1 = p.1 ∘ s

/-- The configuration space `N_n` of `n` unordered distinct points of `ℂ`: injective maps
`Fin n → ℂ` (the ordered configuration space `M_n`) modulo permutations of `Fin n`.
See more: González-Meneses, Basic results on braid groups, §1.1, p. 5. -/
def UConf (n : ℕ) : Type := Quot (UConfRel n)

/-- The quotient topology on `N_n`, from the subspace topology of `M_n ⊆ ℂⁿ`.
See more: González-Meneses, Basic results on braid groups, §1.1, p. 5. -/
instance (n : ℕ) : TopologicalSpace (UConf n) := inferInstanceAs (TopologicalSpace (Quot _))

/-- The basepoint `{0, 1, …, n - 1}` of `N_n`. Ours: the source's `{1, …, n}` shifted by `-1`. -/
def base (n : ℕ) : UConf n :=
  Quot.mk _ ⟨fun k => (k.val : ℂ), fun _ _ h => Fin.ext (Nat.cast_injective (R := ℂ) h)⟩

/-- The positions at time `t` of the half turn `g_i`: the points `i` and `i + 1` sit at
`i + 1/2 ∓ e^{π i t} / 2`, the others at `k`. At `t = 0` this is the basepoint; at `t = 1` the two
points are exchanged. The point `i` passes below the point `i + 1`: the turn is
counter-clockwise. Ours: the parametrisation.
See more: González-Meneses, Basic results on braid groups, §3.3, p. 24, where the generator `g_i`
is described as the loop exchanging the points `i` and `i + 1` by a half turn. -/
noncomputable def halfTurnPoints (n i : ℕ) (t : unitInterval) : Fin n → ℂ := fun k =>
  if k.val = i then (i : ℂ) + 1 / 2 - Complex.exp (Real.pi * Complex.I * (t : ℝ)) / 2
  else if k.val = i + 1 then (i : ℂ) + 1 / 2 + Complex.exp (Real.pi * Complex.I * (t : ℝ)) / 2
  else (k.val : ℂ)

/-- The geometric-generator hypothesis: `γ` is a loop of `N_n` at the basepoint which traces the
half turn `halfTurnPoints n i`. Ours: the form in which the general statement names `g_i`
without building it for every `n`. -/
def IsHalfTurn (n i : ℕ) (γ : Path (base n) (base n)) : Prop :=
  ∀ t, ∃ h : Function.Injective (halfTurnPoints n i t), γ t = Quot.mk _ ⟨_, h⟩

/-- The homomorphism to geometry, for every `n` (stated, not proved): there is a homomorphism
`B_n → π₁(N_n, base n)` sending each `σ_i` to the class of every loop tracing the
counter-clockwise half turn `g_i`.
See more: González-Meneses, Basic results on braid groups, Definition 1.2, p. 5:
⸢B_{n} = π_{1}(N_{n})⸣; (3.1), p. 19. -/
def ArtinHomStatement (n : ℕ) : Prop :=
  ∃ φ : BraidGroup n →* FundamentalGroup (UConf n) (base n), ∀ (i : Fin (n - 1))
    (γ : Path (base n) (base n)), IsHalfTurn n i γ → φ (sigma i) = .fromPath ⟦γ⟧

/-- Artin's theorem (stated, not proved): the homomorphism of `ArtinHomStatement` is a
bijection. Ours: the statement.
See more: González-Meneses, Basic results on braid groups, Proposition 3.1, p. 20: the braid
group is isomorphic to the fundamental group of `N_n`, with `σ_i` sent to the half turn `g_i`. -/
def ArtinIsoStatement (n : ℕ) : Prop :=
  ∃ φ : BraidGroup n →* FundamentalGroup (UConf n) (base n), Function.Bijective φ ∧
    ∀ (i : Fin (n - 1)) (γ : Path (base n) (base n)), IsHalfTurn n i γ →
      φ (sigma i) = .fromPath ⟦γ⟧

/-- The real part of a point `i + 1/2 + c e^{πit}/2` of the half turn is
`i + 1/2 + c cos(πt)/2`. Ours. -/
theorem re_halfTurn (i : ℕ) (t : unitInterval) (c : ℝ) :
    ((i : ℂ) + 1 / 2 + c * Complex.exp (Real.pi * Complex.I * (t : ℝ)) / 2).re =
      i + 1 / 2 + c * Real.cos (Real.pi * t) / 2 := by
  have he : Real.pi * Complex.I * (t : ℝ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.one_re, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, Complex.I_re, Complex.I_im, Complex.sin_ofReal_im]
  ring

/-- The `n` points of the half turn `g_i` are distinct at every time: the moving pair stays on
the circle of radius `1/2` about `i + 1/2`, whose real parts lie in `[i, i + 1]`, and the fixed
points are the other integers. Ours. -/
theorem halfTurnPoints_injective {n : ℕ} (i : Fin (n - 1)) (t : unitInterval) :
    Function.Injective (halfTurnPoints n i t) := by
  have hc1 := Real.cos_le_one (Real.pi * t)
  have hc2 := Real.neg_one_le_cos (Real.pi * t)
  have hm : ∀ (c : ℝ) (k : ℕ), (c = 1 ∨ c = -1) →
      (i.val : ℂ) + 1 / 2 + c * Complex.exp (Real.pi * Complex.I * (t : ℝ)) / 2 = k →
      k = i.val ∨ k = i.val + 1 := by
    intro c k hc h
    have hr := congrArg Complex.re h
    rw [re_halfTurn, Complex.natCast_re] at hr
    have h1 : (i.val : ℝ) ≤ k := by rcases hc with rfl | rfl <;> linarith
    have h2 : (k : ℝ) ≤ i.val + 1 := by rcases hc with rfl | rfl <;> linarith
    have h1' : i.val ≤ k := by exact_mod_cast h1
    have h2' : k ≤ i.val + 1 := by exact_mod_cast h2
    omega
  have hmM : ∀ k : ℕ,
      (i.val : ℂ) + 1 / 2 - Complex.exp (Real.pi * Complex.I * (t : ℝ)) / 2 = k →
      k = i.val ∨ k = i.val + 1 := fun k h => hm (-1) k (.inr rfl) (by
    rw [← h]
    push_cast
    ring)
  have hmP : ∀ k : ℕ,
      (i.val : ℂ) + 1 / 2 + Complex.exp (Real.pi * Complex.I * (t : ℝ)) / 2 = k →
      k = i.val ∨ k = i.val + 1 := fun k h => hm 1 k (.inl rfl) (by
    rw [← h]
    push_cast
    ring)
  have he := Complex.exp_ne_zero (Real.pi * Complex.I * (t : ℝ))
  intro a b h
  unfold halfTurnPoints at h
  split_ifs at h with ha ha' hb hb' hb hb' hb hb'
  all_goals first
    | exact Fin.ext (by omega)
    | exact Fin.ext (Nat.cast_injective h)
    | exact absurd (by linear_combination -h) he
    | exact absurd (by linear_combination h) he
    | exact absurd (hmM _ h) (by omega)
    | exact absurd (hmP _ h) (by omega)
    | exact absurd (hmM _ h.symm) (by omega)
    | exact absurd (hmP _ h.symm) (by omega)

/-- The geometric generator `g_i` of `N_n`, for every `n`: the loop at `{0, …, n - 1}` in which
the points `i` and `i + 1` are exchanged by a counter-clockwise half turn, the point `i` passing
below. Ours: the loop.
See more: González-Meneses, Basic results on braid groups, §3.3, p. 24. -/
noncomputable def halfTurn (n : ℕ) (i : Fin (n - 1)) : Path (base n) (base n) where
  toFun t := Quot.mk _ ⟨halfTurnPoints n i t, halfTurnPoints_injective i t⟩
  continuous_toFun := by
    refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_pi fun k => ?_) _)
    unfold halfTurnPoints
    split_ifs <;> fun_prop
  source' := by
    refine congrArg (Quot.mk _) (Subtype.ext (funext fun k => ?_))
    show halfTurnPoints n i 0 k = (k.val : ℂ)
    unfold halfTurnPoints
    rw [Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    split_ifs with h1 h2
    · rw [h1]
      ring
    · rw [h2]
      push_cast
      ring
    · rfl
  target' := by
    have hi1 : i.val + 1 < n := by have := i.isLt; omega
    refine Quot.sound ⟨Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi1⟩, funext fun k => ?_⟩
    show (k.val : ℂ) = halfTurnPoints n i 1 (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi1⟩ k)
    unfold halfTurnPoints
    rw [Set.Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
    by_cases h1 : k = ⟨i.val, by omega⟩
    · rw [h1, Equiv.swap_apply_left, if_neg (by show ¬ i.val + 1 = i.val; omega),
        if_pos rfl]
      push_cast
      ring
    · by_cases h2 : k = ⟨i.val + 1, hi1⟩
      · rw [h2, Equiv.swap_apply_right, if_pos rfl]
        push_cast
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          if_neg fun h => h1 (Fin.ext h), if_neg fun h => h2 (Fin.ext h)]

/-- The loop `halfTurn n i` traces the half turn `halfTurnPoints n i`, so the hypothesis of
`ArtinHomStatement` is met for every `n` and `i`. -/
theorem isHalfTurn_halfTurn (n : ℕ) (i : Fin (n - 1)) : IsHalfTurn n i (halfTurn n i) :=
  fun t => ⟨halfTurnPoints_injective i t, rfl⟩

/-- The two points of `halfTurnPoints 2 0 t` are `1/2 - e^{πit}/2` and `1/2 + e^{πit}/2`. -/
theorem halfTurnPoints_two (t : unitInterval) :
    halfTurnPoints 2 0 t 0 = 1 / 2 - Complex.exp (Real.pi * Complex.I * (t : ℝ)) / 2 ∧
      halfTurnPoints 2 0 t 1 = 1 / 2 + Complex.exp (Real.pi * Complex.I * (t : ℝ)) / 2 := by
  refine ⟨?_, ?_⟩ <;>
    simp only [halfTurnPoints, Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_add, if_true,
      zero_ne_one, one_ne_zero, if_false]

/-- The two points of the half turn in `N_2` are distinct at every time: their difference is
`-e^{πit} ≠ 0`. -/
theorem halfTurnPoints_two_injective (t : unitInterval) :
    Function.Injective (halfTurnPoints 2 0 t) := by
  intro a b h
  have hne : halfTurnPoints 2 0 t 0 ≠ halfTurnPoints 2 0 t 1 := by
    rw [(halfTurnPoints_two t).1, (halfTurnPoints_two t).2]
    intro h'
    have := Complex.exp_ne_zero (Real.pi * Complex.I * (t : ℝ))
    apply this
    linear_combination -h'
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd h hne
  · exact absurd h.symm hne
  · rfl

/-- The half turn `g_1` of `N_2` as a loop at `base 2 = {0, 1}`: the point `0` passes below the
point `1`, counter-clockwise, and the two are exchanged at `t = 1`. Ours: the loop.
See more: González-Meneses, Basic results on braid groups, §3.3, p. 24. -/
noncomputable def halfTurnTwo : Path (base 2) (base 2) where
  toFun t := Quot.mk _ ⟨halfTurnPoints 2 0 t, halfTurnPoints_two_injective t⟩
  continuous_toFun := by
    refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_pi fun k => ?_) _)
    unfold halfTurnPoints
    split_ifs <;> fun_prop
  source' := by
    refine congrArg (Quot.mk _) (Subtype.ext (funext fun k => ?_))
    fin_cases k <;>
      simp only [halfTurnPoints_two, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, Fin.zero_eta, Fin.mk_one, Nat.cast_zero, Nat.cast_one] <;> norm_num
  target' := by
    refine Quot.sound ⟨Equiv.swap 0 1, funext fun k => ?_⟩
    fin_cases k <;>
      simp only [halfTurnPoints_two, Set.Icc.coe_one, Complex.ofReal_one, mul_one,
        Complex.exp_pi_mul_I, Function.comp_apply, Fin.zero_eta, Fin.mk_one,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Nat.cast_zero, Nat.cast_one] <;> norm_num

/-- At `n = 2` the general loop is `halfTurnTwo`. -/
theorem halfTurn_two : halfTurn 2 0 = halfTurnTwo := rfl

/-- The loop `halfTurnTwo` traces the half turn `halfTurnPoints 2 0`. -/
theorem isHalfTurn_halfTurnTwo : IsHalfTurn 2 0 halfTurnTwo :=
  fun t => ⟨halfTurnPoints_two_injective t, rfl⟩

/-- Every relator of `A_1` maps to `1` under `σ_1 ↦ [g_1]`: the only relator is `w w⁻¹`. -/
theorem halfTurnTwo_respects : ∀ r ∈ (CoxeterMatrix.A (2 - 1)).braidRelationsSet,
    FreeGroup.lift (fun _ : Fin (2 - 1) =>
      (FundamentalGroup.fromPath ⟦halfTurnTwo⟧ : FundamentalGroup (UConf 2) (base 2))) r = 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  obtain rfl : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, mul_inv_cancel, map_one]

/-- The homomorphism `B_2 → π₁(N_2, {0, 1})`, `σ_1 ↦ [g_1]`, by the universal property of the
presentation. Ours: the homomorphism at `n = 2`.
See more: González-Meneses, Basic results on braid groups, Definition 1.2, p. 5:
⸢B_{n} = π_{1}(N_{n})⸣. -/
noncomputable def toFundamentalGroupTwo : BraidGroup 2 →* FundamentalGroup (UConf 2) (base 2) :=
  PresentedGroup.toGroup halfTurnTwo_respects

/-- `ArtinHomStatement 2` holds: `toFundamentalGroupTwo` sends `σ_1` to the class of every loop
tracing the half turn (any two such loops are equal). -/
theorem artinHomStatement_two : ArtinHomStatement 2 := by
  refine ⟨toFundamentalGroupTwo, fun i γ hγ => ?_⟩
  obtain rfl : i = 0 := Fin.ext (by have := i.isLt; show i.val = 0; omega)
  have hγ' : γ = halfTurnTwo := by
    ext t
    obtain ⟨_, h⟩ := hγ t
    exact h
  rw [hγ']
  exact PresentedGroup.toGroup.of _

/-- The discriminant `{z₁, z₂} ↦ (z₁ - z₂)²` of `N_2`, with values in `ℂ ∖ {0}`; the square makes
it independent of the order of the two points. Ours. -/
noncomputable def discTwo : C(UConf 2, {z : ℂ // z ≠ 0}) where
  toFun := Quot.lift (fun p => ⟨(p.1 0 - p.1 1) ^ 2, pow_ne_zero 2 (sub_ne_zero.2
      fun h => zero_ne_one (p.2 h))⟩) fun p ⟨qf, hqf⟩ ⟨s, hs⟩ => by
    obtain rfl : qf = p.1 ∘ s := hs
    have hs2 : ∀ s : Equiv.Perm (Fin 2), s = 1 ∨ s = Equiv.swap 0 1 := by decide
    refine Subtype.ext ?_
    rcases hs2 s with rfl | rfl
    · rfl
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
  continuous_toFun := continuous_quot_lift _ (Continuous.subtype_mk
    ((((continuous_apply 0).comp continuous_subtype_val).sub
      ((continuous_apply 1).comp continuous_subtype_val)).pow 2) _)

/-- The discriminant is `1` at the basepoint `{0, 1}`. -/
theorem discTwo_base : discTwo (base 2) = ⟨1, one_ne_zero⟩ := by
  refine Subtype.ext ?_
  show ((((0 : Fin 2).val : ℂ) - ((1 : Fin 2).val : ℂ)) ^ 2) = 1
  norm_num

/-- `0 ∈ ℂ` lies over `1` for the covering `exp : ℂ → ℂ ∖ {0}`. -/
noncomputable def zeroOverOne : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹'
    {⟨1, one_ne_zero⟩} :=
  ⟨0, Subtype.ext Complex.exp_zero⟩

/-- The winding homomorphism `π₁(N_2, {0, 1}) → 2πi ℤ`: push a loop forward by the discriminant
`(z₁ - z₂)²` and read the endpoint of its lift through `exp` from `0`. Ours: the invariant, made
of Mathlib's `IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite` for `exp`. -/
noncomputable def windTwo : FundamentalGroup (UConf 2) (base 2) →*
    (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)))ᵐᵒᵖ :=
  (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite zeroOverOne).comp
    (FundamentalGroup.mapOfEq discTwo discTwo_base)

/-- The path `t ↦ 2πi t` of `ℂ` from `0` to `2πi`: the lift through `exp` of the loop
`t ↦ e^{2πit}`. Ours. -/
noncomputable def windLine : Path (0 : ℂ) (2 * Real.pi * Complex.I) where
  toFun t := 2 * Real.pi * Complex.I * (t : ℝ)
  continuous_toFun := by fun_prop
  source' := by simp only [Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero]
  target' := by simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one]

/-- `2πi ∈ ℂ` lies over `1` for the covering `exp : ℂ → ℂ ∖ {0}`. -/
noncomputable def twoPiIOverOne : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹'
    {⟨1, one_ne_zero⟩} :=
  ⟨2 * Real.pi * Complex.I, Subtype.ext Complex.exp_two_pi_mul_I⟩

/-- Along the half turn, the discriminant is `(z₁ - z₂)² = (-e^{πit})² = e^{2πit}`: it runs once
counter-clockwise around `0`. Ours. -/
theorem discTwo_halfTurnTwo (t : unitInterval) :
    ((discTwo (halfTurnTwo t)) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) := by
  show (halfTurnPoints 2 0 t 0 - halfTurnPoints 2 0 t 1) ^ 2 = _
  have he : Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) =
      Complex.exp (Real.pi * Complex.I * (t : ℝ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    ring_nf
  rw [(halfTurnPoints_two t).1, (halfTurnPoints_two t).2, he]
  ring

/-- The winding of the half turn is `2πi`: the discriminant of `g_1` winds once,
counter-clockwise, around `0`. Ours: the computation, by the lift `windLine`. -/
theorem windTwo_halfTurnTwo : windTwo (.fromPath ⟦halfTurnTwo⟧) =
    MulOpposite.op (Multiplicative.ofAdd
      ⟨2 * Real.pi * Complex.I, AddSubgroup.mem_zmultiples _⟩) := by
  rw [windTwo, MonoidHom.comp_apply,
    IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff,
    Complex.isCoveringMap_exp.monodromy_eq_of_map_eq (ey := twoPiIOverOne) ⟦windLine⟧ ?_]
  · show (2 * Real.pi * Complex.I : ℂ) + 0 = 2 * Real.pi * Complex.I
    rw [add_zero]
  · rw [FundamentalGroup.mapOfEq_apply]
    exact eq_of_heq (Path.Homotopic.hpath_hext fun t => Subtype.ext (by
      show Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) = ((discTwo (halfTurnTwo t)) : ℂ)
      rw [discTwo_halfTurnTwo]))

/-- The homomorphism sends `σ_1` to the class of the counter-clockwise half turn `g_1`. Ours:
the sign fixed by this file. -/
theorem toFundamentalGroupTwo_sigma :
    toFundamentalGroupTwo (sigma (n := 2) 0) = .fromPath ⟦halfTurnTwo⟧ :=
  PresentedGroup.toGroup.of _

/-- The image of `σ_1 ∈ B_2` in `π₁(N_2)` is not trivial: its winding is `2πi ≠ 0`. Ours. -/
theorem toFundamentalGroupTwo_sigma_ne_one : toFundamentalGroupTwo (sigma (n := 2) 0) ≠ 1 := by
  intro h
  have hw := windTwo_halfTurnTwo
  rw [← toFundamentalGroupTwo_sigma, h, map_one, eq_comm, MulOpposite.op_eq_one_iff,
    ofAdd_eq_one] at hw
  exact Complex.two_pi_I_ne_zero (congrArg Subtype.val hw)

/-- The winding of the image of `σ_1 ^ k` is `k · 2πi`. Ours. -/
theorem windTwo_toFundamentalGroupTwo_zpow (k : ℤ) :
    windTwo (toFundamentalGroupTwo (sigma (n := 2) 0 ^ k)) = MulOpposite.op (Multiplicative.ofAdd
      (k • ⟨2 * Real.pi * Complex.I, AddSubgroup.mem_zmultiples _⟩)) := by
  rw [map_zpow, map_zpow, toFundamentalGroupTwo_sigma, windTwo_halfTurnTwo, ← MulOpposite.op_zpow,
    ofAdd_zsmul]

/-- Every element of `B_2` is a power of `σ_1`. -/
theorem zpow_sigma_two_surjective (x : BraidGroup 2) : ∃ k : ℤ, sigma (n := 2) 0 ^ k = x := by
  have htop : Subgroup.closure (Set.range (sigma (n := 2))) = ⊤ :=
    PresentedGroup.closure_range_of _
  have hle : Subgroup.closure (Set.range (sigma (n := 2))) ≤
      Subgroup.zpowers (sigma (n := 2) 0) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; show i.val = 0; omega)
    exact Subgroup.mem_zpowers _
  rw [htop] at hle
  exact Subgroup.mem_zpowers_iff.1 (hle (Subgroup.mem_top x))

/-- `B_2 → π₁(N_2, {0, 1})` is injective: `σ_1 ^ k` has winding `k · 2πi`, which is `0` only
for `k = 0`. The surjectivity (the rest of `ArtinIsoStatement 2`) is not proved here. Ours. -/
theorem toFundamentalGroupTwo_injective : Function.Injective toFundamentalGroupTwo := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨k, rfl⟩ := zpow_sigma_two_surjective x
  have hw := windTwo_toFundamentalGroupTwo_zpow k
  rw [hx, map_one, eq_comm, MulOpposite.op_eq_one_iff, ofAdd_eq_one] at hw
  have hc := congrArg (fun g : AddSubgroup.zmultiples (2 * Real.pi * Complex.I) => (g : ℂ)) hw
  simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul, ZeroMemClass.coe_zero] at hc
  rw [Int.cast_eq_zero.1 ((mul_eq_zero.1 hc).resolve_right Complex.two_pi_I_ne_zero), zpow_zero]

end ConfigBraid
