import Canon.NumberTheory.ModularForms.ModularCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Canon.Aliases.SpaceC

open Matrix Filter CongruenceSubgroup ModularCurve ExtendedUpperHalfPlane Topology
open scoped MatrixGroups UpperHalfPlane Manifold OnePoint ComplexConjugate

noncomputable section

namespace ModularCurve.Sanity

/-- `i` lies in `ℍ` (`Im i = 1 > 0`), while `1` does not (`Im 1 = 0`). -/
theorem I_mem_upperHalfPlane_one_not_mem :
    (∃ z : ℍ, (z : ℂ) = Complex.I) ∧ ¬ ∃ z : ℍ, (z : ℂ) = 1 := by
  refine ⟨⟨UpperHalfPlane.I, UpperHalfPlane.coe_I⟩, ?_⟩
  rintro ⟨z, hz⟩
  have h := congrArg Complex.im hz
  simp at h
  linarith [z.im_pos]

/-- The matrix `(1 0; M 1) ∈ SL(2, ℤ)`. -/
def lowerUnipotent (M : ℤ) : SL(2, ℤ) := ⟨!![1, 0; M, 1], by simp [det_fin_two]⟩

lemma lowerUnipotent_mem_Gamma (M : ℕ) : lowerUnipotent M ∈ Gamma M := by
  rw [Gamma_mem]
  simp [lowerUnipotent]

lemma dvd_of_Gamma_le {M N : ℕ} (h : Gamma M ≤ Gamma N) : N ∣ M := by
  have := (Gamma_mem.mp (h (lowerUnipotent_mem_Gamma M))).2.2.1
  simpa [lowerUnipotent, ZMod.natCast_eq_zero_iff] using this

/-- The principal congruence subgroup `Γ(N)` has level exactly `N` (for `N ≥ 1`). -/
theorem level_Gamma (N : ℕ) [NeZero N] : level (Gamma N) = N := by
  unfold CongruenceSubgroup.level
  apply le_antisymm
  · exact Nat.sInf_le (s := {M : ℕ | 0 < M ∧ Gamma M ≤ Gamma N})
      (And.intro (Nat.pos_of_ne_zero (NeZero.ne N)) le_rfl)
  · refine le_csInf ⟨N, And.intro (Nat.pos_of_ne_zero (NeZero.ne N)) le_rfl⟩ ?_
    rintro M ⟨hM, hle⟩
    exact Nat.le_of_dvd hM (dvd_of_Gamma_le hle)

/-- Degenerate case: the full modular group `SL(2, ℤ) = Γ(1)` has level `1`. -/
theorem level_top : level ⊤ = 1 := by
  rw [← Gamma_one_top]
  exact level_Gamma 1

/-- Degenerate case (decided): the trivial subgroup is not a congruence subgroup (it contains no
`Γ(N)`, `N ≥ 1`), and its level is the junk value `0`. -/
theorem level_bot : level ⊥ = 0 := by
  unfold CongruenceSubgroup.level
  convert Nat.sInf_empty
  ext N
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hN hle
  have h1 := Subgroup.mem_bot.mp (hle (lowerUnipotent_mem_Gamma N))
  have h := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) h1
  simp [lowerUnipotent] at h
  omega

/-- `T = (1 1; 0 1) ∈ Γ₀(N)` identifies `τ` and `τ + 1` on `Y₀(N)`. -/
theorem openCurve_mk_T_smul (N : ℕ) (τ : ℍ) :
    OpenCurve.mk (Gamma0 N) (ModularGroup.T • τ) = OpenCurve.mk (Gamma0 N) τ :=
  Quotient.sound (MulAction.orbitRel_apply.mpr
    ⟨⟨ModularGroup.T, by simp [Gamma0_mem, ModularGroup.coe_T]⟩, rfl⟩)

/-- For the trivial group the projection `ℍ → Y_Γ` is injective: `Y_{1} = ℍ`. -/
theorem openCurve_mk_bot_injective : Function.Injective (OpenCurve.mk ⊥) := by
  intro τ τ' h
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  have : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
  subst this
  simp only [one_smul] at hg
  exact hg.symm

/-- The coordinate `τ`, descended to `Y_{1} = {1}\ℍ`. -/
def coordBot : OpenCurve ⊥ → ℂ :=
  Quotient.lift (fun τ : ℍ => (τ : ℂ)) fun a b h => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp h
    have : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
    subst this
    simp only [one_smul] at hg
    rw [hg]

/-- Agreement: on `Y_{1} = ℍ` the coordinate `τ` is holomorphic for the quotient structure. -/
theorem isHolomorphicOn_coordBot : OpenCurve.IsHolomorphicOn Set.univ coordBot := by
  refine ⟨isOpen_univ, ?_⟩
  have h : coordBot ∘ OpenCurve.mk ⊥ = fun τ : ℍ => (τ : ℂ) := by
    funext τ
    rfl
  rw [h]
  exact UpperHalfPlane.mdifferentiable_coe.mdifferentiableOn

/-- A function on `ℍ`, descended to `Y_{1} = {1}\ℍ`. -/
def liftBot (F : ℍ → ℂ) : OpenCurve ⊥ → ℂ :=
  Quotient.lift F fun a b h => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp h
    have : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
    subst this
    simp only [one_smul] at hg
    rw [hg]

/-- The indicator function of `{τ ∈ ℍ | Im τ > 1}`. -/
def indImGtOne (τ : ℍ) : ℂ := if 1 < τ.im then 1 else 0

/-- The indicator of `{Im τ > 1}` jumps at every point `δ + i` of the line `Im τ = 1`. -/
lemma indImGtOne_not_continuousAt (δ : ℝ) :
    ¬ ContinuousAt indImGtOne ⟨δ + Complex.I, by simp⟩ := by
  intro h
  let d : ℝ → ℍ := fun s =>
    ⟨δ + Real.exp s * Complex.I, by simp [Complex.exp_ofReal_re, Real.exp_pos]⟩
  have hd : Continuous d :=
    UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr (by
      show Continuous fun s : ℝ => (δ : ℂ) + Real.exp s * Complex.I
      fun_prop)
  have hd0 : d 0 = ⟨δ + Complex.I, by simp⟩ := UpperHalfPlane.ext (by simp [d])
  have hc : ContinuousAt (indImGtOne ∘ d) 0 := ContinuousAt.comp (by rwa [hd0]) hd.continuousAt
  have h0 : Tendsto (indImGtOne ∘ d) (𝓝[>] 0) (𝓝 0) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Function.comp_apply, hd0, indImGtOne, if_neg (by simp [UpperHalfPlane.im])] at this
  have h1 : Tendsto (indImGtOne ∘ d) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
    have : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
    simp [indImGtOne, d, UpperHalfPlane.im, Complex.exp_ofReal_re, this]
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- Non-instance: on `Y_{1} = ℍ` the indicator of `{Im τ > 1}` is not holomorphic (it is not
even continuous on the line `Im τ = 1`). -/
theorem not_isHolomorphicOn_indImGtOne :
    ¬ OpenCurve.IsHolomorphicOn Set.univ (liftBot indImGtOne) := by
  rintro ⟨-, h⟩
  have hc : Continuous indImGtOne := by
    have := h.continuousOn
    rwa [Set.preimage_univ, continuousOn_univ] at this
  exact indImGtOne_not_continuousAt 0 hc.continuousAt

/-- Complex conjugation is not complex differentiable anywhere. -/
lemma not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) z := by
  intro h
  have h1 := h.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (conj : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasFDerivAt
  have e := h1.unique h2
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) e
  have eI := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) e
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I] at e1 eI
  have : fderiv ℂ (conj : ℂ → ℂ) z Complex.I = Complex.I := by
    simpa [e1] using (fderiv ℂ (conj : ℂ → ℂ) z).map_smul Complex.I 1
  rw [this] at eI
  have := congrArg Complex.im eI
  simp at this
  linarith

/-- Non-instance separating holomorphic from continuous: on `Y_{1} = ℍ` the function `conj τ` is
continuous but not holomorphic. -/
theorem not_isHolomorphicOn_conj_coordBot :
    ¬ OpenCurve.IsHolomorphicOn Set.univ (conj ∘ coordBot) := by
  rintro ⟨-, h⟩
  have h' := h UpperHalfPlane.I trivial
  rw [Set.preimage_univ, mdifferentiableWithinAt_univ] at h'
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => conj (τ : ℂ)) UpperHalfPlane.I at h'
  rw [UpperHalfPlane.mdifferentiableAt_iff] at h'
  refine not_differentiableAt_conj Complex.I (h'.congr_of_eventuallyEq ?_)
  filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex (z := Complex.I) (by simp)]
    with w hw
  simp only [Function.comp_apply] at hw ⊢
  rw [hw, id]

/-- The horoball `{∞} ∪ {Im τ > 1}` is open in `ℍ ∪ ℙ¹(ℚ)`: the Satake topology, not the
disjoint-union topology (in which `∞` has no neighbourhood meeting `ℍ`). -/
theorem isOpen_horoball_infty :
    IsOpen (insert (cusp ∞) (ofUpperHalfPlane '' {τ : ℍ | 1 < τ.im}) :
      Set ExtendedUpperHalfPlane) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨∞, 1, one_pos, rfl⟩)

/-- On `X(1)` the cusps `∞` and `0 = S∞` are the same point: `SL(2, ℤ)` has one cusp. -/
theorem compactCurve_top_mk_cusp_infty_eq_zero :
    CompactCurve.mk ⊤ (cusp ∞) = CompactCurve.mk ⊤ (cusp ((0 : ℚ) : OnePoint ℚ)) := by
  refine Quotient.sound (MulAction.orbitRel_apply.mpr
    ⟨⟨ModularGroup.S, Subgroup.mem_top _⟩, ?_⟩)
  show Sum.inr (Matrix.SpecialLinearGroup.mapGL ℚ ModularGroup.S • ((0 : ℚ) : OnePoint ℚ)) =
    Sum.inr (∞ : OnePoint ℚ)
  rw [OnePoint.smul_some_eq_ite]
  simp [ModularGroup.coe_S]

/-- For the trivial group the cusps `∞` and `0` are distinct points of `X_Γ`. -/
theorem compactCurve_bot_mk_cusp_infty_ne_zero :
    CompactCurve.mk ⊥ (cusp ∞) ≠ CompactCurve.mk ⊥ (cusp ((0 : ℚ) : OnePoint ℚ)) := by
  intro h
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  have : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
  subst this
  simp only [one_smul] at hg
  exact OnePoint.coe_ne_infty _ (Sum.inr_injective hg)

/-- Every open set of the Satake topology containing the cusp `∞` contains a horoball
`{Im τ > t}`. -/
lemma exists_horoball_subset_of_isOpen {s : Set ExtendedUpperHalfPlane} (hs : IsOpen s)
    (h : cusp ∞ ∈ s) : ∃ t : ℝ, ∀ τ : ℍ, t < τ.im → ofUpperHalfPlane τ ∈ s := by
  have hs' : TopologicalSpace.GenerateOpen _ s := hs
  clear hs
  revert h
  induction hs' with
  | basic u hu =>
    intro h
    rcases hu with ⟨U, -, rfl⟩ | ⟨α, t, -, rfl⟩
    · obtain ⟨τ, -, hτ⟩ := h
      exact absurd hτ Sum.inl_ne_inr
    · rcases h with h | ⟨τ, -, hτ⟩
      · cases Sum.inr_injective h
        exact ⟨t, fun τ hτ => Or.inr ⟨τ, hτ, rfl⟩⟩
      · exact absurd hτ Sum.inl_ne_inr
  | univ => exact fun _ => ⟨0, fun _ _ => trivial⟩
  | inter s u _ _ ihs ihu =>
    intro h
    obtain ⟨t₁, h₁⟩ := ihs h.1
    obtain ⟨t₂, h₂⟩ := ihu h.2
    exact ⟨max t₁ t₂, fun τ hτ => ⟨h₁ τ ((le_max_left _ _).trans_lt hτ),
      h₂ τ ((le_max_right _ _).trans_lt hτ)⟩⟩
  | sUnion S _ ih =>
    rintro ⟨u, hu, hx⟩
    obtain ⟨t, ht⟩ := ih u hu hx
    exact ⟨t, fun τ hτ => ⟨u, hu, ht τ hτ⟩⟩

/-- Every neighbourhood of the cusp `∞` in the Satake topology meets the image of `ℍ`. -/
theorem exists_ofUpperHalfPlane_mem_of_isOpen {s : Set ExtendedUpperHalfPlane} (hs : IsOpen s)
    (h : cusp ∞ ∈ s) : ∃ τ : ℍ, ofUpperHalfPlane τ ∈ s := by
  obtain ⟨t, ht⟩ := exists_horoball_subset_of_isOpen hs h
  refine ⟨⟨(max t 0 + 1 : ℝ) * Complex.I, by simp; positivity⟩, ht _ ?_⟩
  show t < ((max t 0 + 1 : ℝ) * Complex.I).im
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_one, mul_zero, add_zero]
  linarith [le_max_left t 0]

/-- For the trivial group the projection `ℍ ∪ ℙ¹(ℚ) → X_Γ` is injective. -/
lemma compactCurve_mk_bot_injective : Function.Injective (CompactCurve.mk ⊥) := by
  intro a b h
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  have : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
  subst this
  simp only [one_smul] at hg
  exact hg.symm

/-- A function on `ℍ ∪ ℙ¹(ℚ)`, descended to `X_{1} = {1}\(ℍ ∪ ℙ¹(ℚ))`. -/
def liftBotX (F : ExtendedUpperHalfPlane → ℂ) : CompactCurve ⊥ → ℂ :=
  Quotient.lift F fun a b h => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp h
    have : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
    subst this
    simp only [one_smul] at hg
    rw [hg]

/-- The function on `X_{1}` equal to `0` on the image of `ℍ` and to `1` at the cusps. -/
def cuspIndicatorBot : CompactCurve ⊥ → ℂ := liftBotX (Sum.elim (fun _ => 0) (fun _ => 1))

/-- Non-instance: on `X_{1}` the function equal to `0` on the image of `ℍ` and to `1` at the
cusps is not holomorphic, although its pullback to `ℍ` (the constant `0`) is: holomorphy on `X_Γ`
includes the behaviour at the cusps. -/
theorem not_isHolomorphicOn_cuspIndicatorBot :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cuspIndicatorBot ∘ CompactCurve.mk ⊥ ∘ ofUpperHalfPlane) ∧
      ¬ CompactCurve.IsHolomorphicOn Set.univ cuspIndicatorBot := by
  refine ⟨mdifferentiable_const (c := (0 : ℂ)), ?_⟩
  rintro ⟨-, hc, -⟩
  have hF : Continuous (cuspIndicatorBot ∘ CompactCurve.mk ⊥) :=
    (continuousOn_univ.mp hc).comp continuous_quotient_mk'
  obtain ⟨τ, hτ⟩ := exists_ofUpperHalfPlane_mem_of_isOpen
    (isOpen_compl_singleton (x := (0 : ℂ)) |>.preimage hF) (one_ne_zero (α := ℂ))
  exact hτ rfl

/-- The constant functions are meromorphic on `X_Γ`: `ℂ ⊆ K_Γ`. -/
theorem const_mem_modularFunctionField (Γ : Subgroup SL(2, ℤ)) (c : ℂ) :
    Germ.ofFun (fun _ : CompactCurve Γ => c) ∈ modularFunctionField Γ :=
  Subring.subset_closure ⟨fun _ => c, fun x => ⟨Set.univ, Set.mem_univ x, fun _ => c, fun _ => 1,
    ⟨isOpen_univ, continuousOn_const, mdifferentiableOn_const⟩,
    ⟨isOpen_univ, continuousOn_const, mdifferentiableOn_const⟩,
    fun _ _ _ => ⟨one_ne_zero, (div_one c).symm⟩⟩, rfl⟩

/-- Elements of `K_Γ` are functions modulo finite sets, which is what makes `K_Γ` a field: a
function equal to a constant `c ≠ 0` off one point `x₀` is invertible in `K_Γ`, whatever its
value at `x₀` (in a ring of pointwise functions it is not a unit when that value is `0`). -/
theorem isUnit_of_eq_const_off_point {Γ : Subgroup SL(2, ℤ)} (c : ℂ) (hc : c ≠ 0)
    (x₀ : CompactCurve Γ) (u : CompactCurve Γ → ℂ) (hu : ∀ y, y ≠ x₀ → u y = c)
    (h : Germ.ofFun u ∈ modularFunctionField Γ) :
    IsUnit (⟨Germ.ofFun u, h⟩ : modularFunctionField Γ) := by
  refine IsUnit.of_mul_eq_one
    ⟨Germ.ofFun (fun _ => c⁻¹), const_mem_modularFunctionField Γ c⁻¹⟩ (Subtype.ext ?_)
  show Germ.ofFun u * Germ.ofFun (fun _ => c⁻¹) =
    (1 : Germ (cofinite : Filter (CompactCurve Γ)) ℂ)
  rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  refine eventually_cofinite.mpr ((Set.finite_singleton x₀).subset ?_)
  intro y hy
  by_contra hne
  exact hy (by simp [hu y hne, hc])

/-- `ℍ ↪ ℍ ∪ ℙ¹(ℚ)` is continuous for the Satake topology. -/
lemma continuous_ofUpperHalfPlane : Continuous ofUpperHalfPlane := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro s (⟨U, hU, rfl⟩ | ⟨α, t, -, rfl⟩)
  · show IsOpen (Sum.inl ⁻¹' (Sum.inl '' U : Set (ℍ ⊕ OnePoint ℚ)))
    rwa [Sum.inl_injective.preimage_image]
  · show IsOpen (Sum.inl ⁻¹' (insert (Sum.inr α) (Sum.inl '' UpperHalfPlane.horoball α t) :
      Set (ℍ ⊕ OnePoint ℚ)))
    have : (Sum.inl ⁻¹' (insert (Sum.inr α) (Sum.inl '' UpperHalfPlane.horoball α t) :
        Set (ℍ ⊕ OnePoint ℚ))) = UpperHalfPlane.horoball α t := by
      ext τ
      simp
    rw [this]
    cases α with
    | infty => exact isOpen_lt continuous_const UpperHalfPlane.continuous_im
    | coe q =>
      exact isOpen_lt (UpperHalfPlane.continuous_coe.dist continuous_const) continuous_const

/-- In `ℍ ∪ ℙ¹(ℚ)` the complement of the cusp `∞` is open (the image of `ℍ` together with
the horoballs at the cusps `q ∈ ℚ`). -/
lemma isOpen_compl_cusp_infty : IsOpen ({cusp ∞}ᶜ : Set ExtendedUpperHalfPlane) := by
  have : ({cusp ∞}ᶜ : Set ExtendedUpperHalfPlane) = ofUpperHalfPlane '' Set.univ ∪
      ⋃ q : ℚ, insert (cusp q) (ofUpperHalfPlane '' UpperHalfPlane.horoball q 1) := by
    refine Set.ext fun p => ?_
    rcases p with τ | α
    · exact iff_of_true (fun h => Sum.inl_ne_inr h) (Or.inl ⟨τ, trivial, rfl⟩)
    induction α using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun h => h rfl) ?_
      rintro (⟨τ, -, hτ⟩ | hq)
      · exact Sum.inl_ne_inr hτ
      · obtain ⟨q, hq | ⟨τ, -, hτ⟩⟩ := Set.mem_iUnion.mp hq
        · exact OnePoint.coe_ne_infty q (Sum.inr_injective hq).symm
        · exact Sum.inl_ne_inr hτ
    | coe q =>
      exact iff_of_true (fun h => OnePoint.coe_ne_infty q (Sum.inr_injective h))
        (Or.inr (Set.mem_iUnion.mpr ⟨q, Or.inl rfl⟩))
  rw [this]
  exact (TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨Set.univ, isOpen_univ, rfl⟩)).union
    (isOpen_iUnion fun q => TopologicalSpace.isOpen_generateFrom_of_mem
      (Or.inr ⟨q, 1, one_pos, rfl⟩))

/-- The point `mk (cusp ∞)` of `X_{1}`. -/
abbrev cuspInftyBot : CompactCurve ⊥ := CompactCurve.mk ⊥ (cusp ∞)

open scoped Classical in
/-- The function on `X_{1}` equal to `1` off the point `∞` and to `0` at `∞`. -/
def pointIndicatorBot (y : CompactCurve ⊥) : ℂ := if y = cuspInftyBot then 0 else 1

/-- Constants are holomorphic on every open subset of `X_Γ`. -/
lemma isHolomorphicOn_const {Γ : Subgroup SL(2, ℤ)} {U : Set (CompactCurve Γ)} (hU : IsOpen U)
    (c : ℂ) : CompactCurve.IsHolomorphicOn U (fun _ => c) :=
  ⟨hU, continuousOn_const, mdifferentiableOn_const⟩

/-- A free value: the function equal to `1` off the point `∞` of `X_{1}` and to `0` at `∞` is
meromorphic (near `∞` it is `1 / 1` off `∞`, its value at `∞` being free). -/
theorem isMeromorphic_pointIndicatorBot : CompactCurve.IsMeromorphic pointIndicatorBot := by
  intro x
  by_cases hx : x = cuspInftyBot
  · refine ⟨Set.univ, trivial, fun _ => 1, fun _ => 1, isHolomorphicOn_const isOpen_univ 1,
      isHolomorphicOn_const isOpen_univ 1, fun y _ hy => ⟨one_ne_zero, ?_⟩⟩
    simp [pointIndicatorBot, ← hx, hy]
  · have hU : IsOpen ({cuspInftyBot}ᶜ : Set (CompactCurve ⊥)) := by
      refine isQuotientMap_quotient_mk'.isOpen_preimage.mp ?_
      convert isOpen_compl_cusp_infty using 1
      ext p
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact compactCurve_mk_bot_injective.eq_iff.not
    refine ⟨{cuspInftyBot}ᶜ, hx, fun _ => 1, fun _ => 1, isHolomorphicOn_const hU 1,
      isHolomorphicOn_const hU 1, fun y hy _ => ⟨one_ne_zero, ?_⟩⟩
    simp [pointIndicatorBot, Set.mem_compl_singleton_iff.mp hy]

/-- Non-instance: on `X_{1}` the indicator of `{Im τ > 1}` (`0` at the cusps) is not meromorphic:
near `i` a quotient `g / h` is continuous off `i`, and the indicator jumps at `δ + i`, `δ ≠ 0`. -/
theorem not_isMeromorphic_indImGtOne :
    ¬ CompactCurve.IsMeromorphic (liftBotX (Sum.elim indImGtOne fun _ => 0)) := by
  intro hm
  obtain ⟨U, hxU, g, h, ⟨hU, -, hg⟩, ⟨-, -, hh⟩, hfgh⟩ :=
    hm (CompactCurve.mk ⊥ (ofUpperHalfPlane UpperHalfPlane.I))
  set W := (CompactCurve.mk ⊥ ∘ ofUpperHalfPlane) ⁻¹' U with hWdef
  have hW : IsOpen W := hU.preimage (continuous_quotient_mk'.comp continuous_ofUpperHalfPlane)
  let c : ℝ → ℍ := fun s => ⟨s + Complex.I, by simp⟩
  have hc : Continuous c :=
    UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr (by
      show Continuous fun s : ℝ => (s : ℂ) + Complex.I
      fun_prop)
  have hc0 : c 0 = UpperHalfPlane.I := UpperHalfPlane.ext (by simp [c])
  obtain ⟨δ, hδW, hδ⟩ : ∃ δ : ℝ, c δ ∈ W ∧ δ ≠ 0 :=
    (((hc.tendsto 0).eventually (hW.mem_nhds (by rw [hc0]; exact hxU))).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : ℝ))
  have hne : c δ ≠ UpperHalfPlane.I := fun h' => hδ (by
    simpa [c] using congrArg UpperHalfPlane.re h')
  have hev : indImGtOne =ᶠ[𝓝 (c δ)] fun τ => g (CompactCurve.mk ⊥ (ofUpperHalfPlane τ)) /
      h (CompactCurve.mk ⊥ (ofUpperHalfPlane τ)) := by
    filter_upwards [hW.mem_nhds hδW, isOpen_compl_singleton.mem_nhds hne] with τ hτ hτI
    refine (hfgh _ hτ fun e => hτI ?_).2
    exact Sum.inl_injective (compactCurve_mk_bot_injective e)
  have hcont : ContinuousAt (fun τ => g (CompactCurve.mk ⊥ (ofUpperHalfPlane τ)) /
      h (CompactCurve.mk ⊥ (ofUpperHalfPlane τ))) (c δ) := by
    refine ContinuousAt.div ?_ ?_ (hfgh _ hδW fun e => hne ?_).1
    · exact hg.continuousOn.continuousAt (hW.mem_nhds hδW)
    · exact hh.continuousOn.continuousAt (hW.mem_nhds hδW)
    · exact Sum.inl_injective (compactCurve_mk_bot_injective e)
  exact indImGtOne_not_continuousAt δ (hcont.congr hev.symm)

/-- `ℍ ↪ ℍ ∪ ℙ¹(ℚ)` is an open embedding for the Satake topology. -/
lemma isOpenEmbedding_ofUpperHalfPlane : Topology.IsOpenEmbedding ofUpperHalfPlane :=
  .of_continuous_injective_isOpenMap continuous_ofUpperHalfPlane Sum.inl_injective
    fun _ hU => TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨_, hU, rfl⟩)

/-- For the trivial group the projection `ℍ ∪ ℙ¹(ℚ) → X_Γ` is an open embedding. -/
lemma isOpenEmbedding_compactCurve_mk_bot : Topology.IsOpenEmbedding (CompactCurve.mk ⊥) :=
  .of_continuous_injective_isOpenMap continuous_quotient_mk' compactCurve_mk_bot_injective
    fun s hs => isQuotientMap_quotient_mk'.isOpen_preimage.mp
      (by show IsOpen (CompactCurve.mk ⊥ ⁻¹' _)
          rwa [compactCurve_mk_bot_injective.preimage_image])

/-- In `ℍ ∪ ℙ¹(ℚ)` the complement of the point `i` is open. -/
lemma isOpen_compl_ofUpperHalfPlane_I :
    IsOpen ({ofUpperHalfPlane UpperHalfPlane.I}ᶜ : Set ExtendedUpperHalfPlane) := by
  refine isOpen_iff_forall_mem_open.mpr fun p hp => ?_
  rcases p with τ | α
  · refine ⟨ofUpperHalfPlane '' {UpperHalfPlane.I}ᶜ, ?_,
      isOpenEmbedding_ofUpperHalfPlane.isOpenMap _ isOpen_compl_singleton, τ, ?_, rfl⟩
    · rintro _ ⟨σ, hσ, rfl⟩ h
      exact hσ (Sum.inl_injective h)
    · exact fun h => hp (congrArg ofUpperHalfPlane h)
  induction α using OnePoint.rec with
  | infty =>
    refine ⟨_, ?_, TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨∞, 1, one_pos, rfl⟩),
      Or.inl rfl⟩
    rintro _ (rfl | ⟨τ, hτ, rfl⟩) h'
    · exact Sum.inl_ne_inr h'.symm
    · cases Sum.inl_injective h'
      simp [UpperHalfPlane.horoball] at hτ
  | coe q =>
    refine ⟨_, ?_, TopologicalSpace.isOpen_generateFrom_of_mem
      (Or.inr ⟨q, 1 / 2, one_half_pos, rfl⟩), Or.inl rfl⟩
    rintro _ (rfl | ⟨τ, hτ, rfl⟩) h'
    · exact Sum.inl_ne_inr h'.symm
    · cases Sum.inl_injective h'
      have hd : dist (UpperHalfPlane.I : ℂ) ((q : ℂ) + (1 / 2 : ℝ) * Complex.I) < 1 / 2 := hτ
      rw [Complex.dist_eq] at hd
      have := (Complex.abs_im_le_norm _).trans_lt hd
      norm_num at this

/-- The function `1 / (τ - i)` on `ℍ ∪ ℙ¹(ℚ)`, with the value `1 / (α - i)` at a cusp
`α ∈ ℚ` and `0` at the cusp `∞` (its limits there); at `τ = i` it has the junk value `0`. -/
def invSubI : ExtendedUpperHalfPlane → ℂ :=
  Sum.elim (fun τ : ℍ => 1 / ((τ : ℂ) - Complex.I))
    (fun α => OnePoint.elim α 0 fun q : ℚ => 1 / ((q : ℂ) - Complex.I))

/-- `invSubI` is continuous at every point of `ℍ ∪ ℙ¹(ℚ)` other than `i`, for the Satake
topology: at a cusp `q ∈ ℚ` because the horoballs at `q` shrink to `q`, at the cusp `∞` because
`|τ - i| ≥ Im τ - 1`. -/
lemma continuousAt_invSubI {p : ExtendedUpperHalfPlane}
    (hp : p ≠ ofUpperHalfPlane UpperHalfPlane.I) : ContinuousAt invSubI p := by
  rcases p with τ | α
  · have hne : (τ : ℂ) - Complex.I ≠ 0 := sub_ne_zero.mpr fun h =>
      hp (congrArg ofUpperHalfPlane (UpperHalfPlane.ext h))
    refine isOpenEmbedding_ofUpperHalfPlane.continuousAt_iff.mp ?_
    exact continuousAt_const.div
      (UpperHalfPlane.continuous_coe.continuousAt.sub continuousAt_const) hne
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  induction α using OnePoint.rec with
  | infty =>
    refine mem_of_superset ((TopologicalSpace.isOpen_generateFrom_of_mem
      (Or.inr ⟨∞, 1 + 1 / ε, by positivity, rfl⟩)).mem_nhds (Or.inl rfl)) ?_
    rintro _ (rfl | ⟨τ, hτ, rfl⟩)
    · show dist _ _ < ε
      rwa [dist_self]
    have hτ' : 1 + 1 / ε < τ.im := hτ
    have him : 1 / ε < ‖(τ : ℂ) - Complex.I‖ := by
      refine lt_of_lt_of_le ?_ (Complex.im_le_norm _)
      simp only [Complex.sub_im, Complex.I_im]
      exact lt_sub_iff_add_lt'.mpr hτ'
    have hpos : 0 < ‖(τ : ℂ) - Complex.I‖ := lt_trans (by positivity) him
    show dist (1 / ((τ : ℂ) - Complex.I))
      (OnePoint.elim (∞ : OnePoint ℚ) 0 fun q : ℚ => 1 / ((q : ℂ) - Complex.I)) < ε
    rw [OnePoint.elim_infty, dist_zero_right, norm_div, norm_one, div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at him
    linarith
  | coe q =>
    have hq : ((q : ℂ) - Complex.I) ≠ 0 := fun h => by
      simpa using congrArg Complex.im (sub_eq_zero.mp h)
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.mp
      ((continuousAt_const (y := (1 : ℂ))).div (continuousAt_id.sub continuousAt_const) hq) ε hε
    refine mem_of_superset ((TopologicalSpace.isOpen_generateFrom_of_mem
      (Or.inr ⟨(q : OnePoint ℚ), δ / 2, by positivity, rfl⟩)).mem_nhds (Or.inl rfl)) ?_
    rintro _ (rfl | ⟨τ, hτ, rfl⟩)
    · show dist _ _ < ε
      rwa [dist_self]
    have hτ' : dist (τ : ℂ) ((q : ℂ) + (δ / 2 : ℝ) * Complex.I) < δ / 2 := hτ
    have hd : dist (τ : ℂ) (q : ℂ) < δ := by
      calc dist (τ : ℂ) (q : ℂ)
          ≤ dist (τ : ℂ) ((q : ℂ) + (δ / 2 : ℝ) * Complex.I) +
            dist ((q : ℂ) + (δ / 2 : ℝ) * Complex.I) (q : ℂ) := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := by
          refine add_lt_add_of_lt_of_le hτ' (le_of_eq ?_)
          rw [Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ = δ := add_halves δ
    exact hδε hd

/-- The function `1 / (τ - i)` on `X_{1}`, with the values `1 / (α - i)` at the cusps
`α ∈ ℚ` and `0` at `∞`. -/
def invSubIBot : CompactCurve ⊥ → ℂ := liftBotX invSubI

/-- The denominator `τ - i` on the image of `ℍ` in `X_{1}` (junk value `1` at the cusps). -/
def subIBot : CompactCurve ⊥ → ℂ := liftBotX (Sum.elim (fun τ : ℍ => (τ : ℂ) - Complex.I) 1)

/-- A pole: on `X_{1}` the function `1 / (τ - i)` (values `1 / (α - i)` at `α ∈ ℚ`, `0` at `∞`) is
meromorphic, as `1 / (τ - i)` near `i`, and it is unbounded on every neighbourhood of `i`: a
meromorphic function may have a pole. -/
theorem isMeromorphic_invSubIBot_and_unbounded :
    CompactCurve.IsMeromorphic invSubIBot ∧
      ∀ U ∈ 𝓝 (CompactCurve.mk ⊥ (ofUpperHalfPlane UpperHalfPlane.I)), ∀ M : ℝ,
        ∃ y ∈ U, M < ‖invSubIBot y‖ := by
  have hmk := isOpenEmbedding_compactCurve_mk_bot
  have hof := isOpenEmbedding_ofUpperHalfPlane
  refine ⟨fun x => ?_, fun U hU M => ?_⟩
  · by_cases hx : x = CompactCurve.mk ⊥ (ofUpperHalfPlane UpperHalfPlane.I)
    ·
      have hV : IsOpen (CompactCurve.mk ⊥ '' Set.range ofUpperHalfPlane) :=
        hmk.isOpenMap _ hof.isOpen_range
      refine ⟨CompactCurve.mk ⊥ '' Set.range ofUpperHalfPlane, ⟨_, ⟨_, rfl⟩, hx.symm⟩,
        fun _ => 1, subIBot, isHolomorphicOn_const hV 1, ⟨hV, ?_, ?_⟩, ?_⟩
      · rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
        refine ContinuousAt.continuousWithinAt (hmk.continuousAt_iff (g := subIBot).mp ?_)
        exact hof.continuousAt_iff.mp
          (UpperHalfPlane.continuous_coe.continuousAt.sub continuousAt_const)
      · intro τ _
        exact (UpperHalfPlane.mdifferentiable_coe.sub mdifferentiable_const
          τ).mdifferentiableWithinAt
      · rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩ hy
        have hne : (τ : ℂ) - Complex.I ≠ 0 := sub_ne_zero.mpr fun h =>
          hy (by rw [hx, show τ = UpperHalfPlane.I from
            UpperHalfPlane.ext (h.trans UpperHalfPlane.coe_I.symm)])
        exact ⟨hne, rfl⟩
    ·
      have hW := isOpen_compl_ofUpperHalfPlane_I
      have hV : IsOpen (CompactCurve.mk ⊥ '' {ofUpperHalfPlane UpperHalfPlane.I}ᶜ) :=
        hmk.isOpenMap _ hW
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      refine ⟨CompactCurve.mk ⊥ '' {ofUpperHalfPlane UpperHalfPlane.I}ᶜ,
        ⟨p, fun h => hx (by rw [Set.mem_singleton_iff.mp h]), rfl⟩, invSubIBot, fun _ => 1,
        ⟨hV, ?_, ?_⟩, isHolomorphicOn_const hV 1, fun y _ _ => ⟨one_ne_zero, ?_⟩⟩
      · rintro _ ⟨q, hq, rfl⟩
        exact (hmk.continuousAt_iff (g := invSubIBot).mp
          (continuousAt_invSubI hq)).continuousWithinAt
      · intro τ hτ
        have hne : (τ : ℂ) - Complex.I ≠ 0 := by
          refine sub_ne_zero.mpr fun h => ?_
          obtain ⟨q, hq, hq'⟩ := hτ
          exact hq (compactCurve_mk_bot_injective hq' ▸ congrArg ofUpperHalfPlane
            (UpperHalfPlane.ext h))
        have hd : DifferentiableAt ℂ (fun z : ℂ => 1 / (z - Complex.I)) (τ : ℂ) :=
          (differentiableAt_const _).div (differentiableAt_id.sub_const _) hne
        exact (hd.mdifferentiableAt.comp τ
          (UpperHalfPlane.mdifferentiable_coe τ)).mdifferentiableWithinAt
      · exact (div_one _).symm
  ·
    let c : ℝ → ℍ := fun s => ⟨s + Complex.I, by simp⟩
    have hc : Continuous c :=
      UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr (by
        show Continuous fun s : ℝ => (s : ℂ) + Complex.I
        fun_prop)
    have hc0 : c 0 = UpperHalfPlane.I := UpperHalfPlane.ext (by simp [c])
    have hcont : Continuous fun s => CompactCurve.mk ⊥ (ofUpperHalfPlane (c s)) :=
      continuous_quotient_mk'.comp (continuous_ofUpperHalfPlane.comp hc)
    have hU' : ∀ᶠ s in 𝓝 (0 : ℝ), CompactCurve.mk ⊥ (ofUpperHalfPlane (c s)) ∈ U :=
      hcont.continuousAt.preimage_mem_nhds (by simpa [hc0] using hU)
    have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < 1 / (|M| + 1) :=
      (continuous_abs.tendsto' 0 0 abs_zero).eventually (gt_mem_nhds (by positivity))
    obtain ⟨s, ⟨hsU, hs⟩, hs0⟩ := ((hU'.and hsmall).filter_mono nhdsWithin_le_nhds |>.and
      self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : ℝ))
    refine ⟨_, hsU, ?_⟩
    have hs0' : 0 < |s| := abs_pos.mpr hs0
    show M < ‖1 / (((s : ℂ) + Complex.I) - Complex.I)‖
    rw [add_sub_cancel_right, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      lt_div_iff₀ hs0']
    rw [lt_div_iff₀ (by positivity)] at hs
    nlinarith [le_abs_self M, abs_nonneg M]

/-- Holomorphic functions on `U` are holomorphic on smaller open sets. -/
lemma isHolomorphicOn_mono {Γ : Subgroup SL(2, ℤ)} {U V : Set (CompactCurve Γ)}
    {f : CompactCurve Γ → ℂ} (h : CompactCurve.IsHolomorphicOn U f) (hV : IsOpen V)
    (hVU : V ⊆ U) : CompactCurve.IsHolomorphicOn V f :=
  ⟨hV, h.2.1.mono hVU, h.2.2.mono (Set.preimage_mono hVU)⟩

/-- Holomorphic functions on `U` are closed under `+`. -/
lemma isHolomorphicOn_add {Γ : Subgroup SL(2, ℤ)} {U : Set (CompactCurve Γ)}
    {f g : CompactCurve Γ → ℂ} (hf : CompactCurve.IsHolomorphicOn U f)
    (hg : CompactCurve.IsHolomorphicOn U g) : CompactCurve.IsHolomorphicOn U (f + g) :=
  ⟨hf.1, hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩

/-- Holomorphic functions on `U` are closed under `×`. -/
lemma isHolomorphicOn_mul {Γ : Subgroup SL(2, ℤ)} {U : Set (CompactCurve Γ)}
    {f g : CompactCurve Γ → ℂ} (hf : CompactCurve.IsHolomorphicOn U f)
    (hg : CompactCurve.IsHolomorphicOn U g) : CompactCurve.IsHolomorphicOn U (f * g) :=
  ⟨hf.1, hf.2.1.mul hg.2.1, hf.2.2.mul hg.2.2⟩

/-- Holomorphic functions on `U` are closed under negation. -/
lemma isHolomorphicOn_neg {Γ : Subgroup SL(2, ℤ)} {U : Set (CompactCurve Γ)}
    {f : CompactCurve Γ → ℂ} (hf : CompactCurve.IsHolomorphicOn U f) :
    CompactCurve.IsHolomorphicOn U (-f) :=
  ⟨hf.1, hf.2.1.neg, hf.2.2.neg⟩

/-- Sums and products of meromorphic functions, as `(g₁h₂ + g₂h₁) / h₁h₂` and
`g₁g₂ / h₁h₂` on the intersection of the two neighbourhoods. -/
lemma isMeromorphic_add_mul {Γ : Subgroup SL(2, ℤ)} {f₁ f₂ : CompactCurve Γ → ℂ}
    (h₁ : CompactCurve.IsMeromorphic f₁) (h₂ : CompactCurve.IsMeromorphic f₂) :
    CompactCurve.IsMeromorphic (f₁ + f₂) ∧ CompactCurve.IsMeromorphic (f₁ * f₂) := by
  have key : ∀ x, ∃ U, x ∈ U ∧ IsOpen U ∧ ∃ g₁ k₁ g₂ k₂ : CompactCurve Γ → ℂ,
      CompactCurve.IsHolomorphicOn U g₁ ∧ CompactCurve.IsHolomorphicOn U k₁ ∧
      CompactCurve.IsHolomorphicOn U g₂ ∧ CompactCurve.IsHolomorphicOn U k₂ ∧
      ∀ y ∈ U, y ≠ x → k₁ y ≠ 0 ∧ k₂ y ≠ 0 ∧ f₁ y = g₁ y / k₁ y ∧ f₂ y = g₂ y / k₂ y := by
    intro x
    obtain ⟨U₁, hx₁, g₁, k₁, hg₁, hk₁, he₁⟩ := h₁ x
    obtain ⟨U₂, hx₂, g₂, k₂, hg₂, hk₂, he₂⟩ := h₂ x
    have hU := hg₁.1.inter hg₂.1
    refine ⟨U₁ ∩ U₂, ⟨hx₁, hx₂⟩, hU, g₁, k₁, g₂, k₂,
      isHolomorphicOn_mono hg₁ hU Set.inter_subset_left,
      isHolomorphicOn_mono hk₁ hU Set.inter_subset_left,
      isHolomorphicOn_mono hg₂ hU Set.inter_subset_right,
      isHolomorphicOn_mono hk₂ hU Set.inter_subset_right, fun y hy hyx => ?_⟩
    obtain ⟨n₁, e₁⟩ := he₁ y hy.1 hyx
    obtain ⟨n₂, e₂⟩ := he₂ y hy.2 hyx
    exact ⟨n₁, n₂, e₁, e₂⟩
  refine ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨U, hx, -, g₁, k₁, g₂, k₂, hg₁, hk₁, hg₂, hk₂, he⟩ := key x
    refine ⟨U, hx, g₁ * k₂ + g₂ * k₁, k₁ * k₂, isHolomorphicOn_add (isHolomorphicOn_mul hg₁ hk₂)
      (isHolomorphicOn_mul hg₂ hk₁), isHolomorphicOn_mul hk₁ hk₂, fun y hy hyx => ?_⟩
    obtain ⟨n₁, n₂, e₁, e₂⟩ := he y hy hyx
    refine ⟨mul_ne_zero n₁ n₂, ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, e₁, e₂]
    field_simp
  · obtain ⟨U, hx, -, g₁, k₁, g₂, k₂, hg₁, hk₁, hg₂, hk₂, he⟩ := key x
    refine ⟨U, hx, g₁ * g₂, k₁ * k₂, isHolomorphicOn_mul hg₁ hg₂, isHolomorphicOn_mul hk₁ hk₂,
      fun y hy hyx => ?_⟩
    obtain ⟨n₁, n₂, e₁, e₂⟩ := he y hy hyx
    refine ⟨mul_ne_zero n₁ n₂, ?_⟩
    simp only [Pi.mul_apply, e₁, e₂]
    field_simp

/-- Negatives of meromorphic functions, as `(-g) / h`. -/
lemma isMeromorphic_neg {Γ : Subgroup SL(2, ℤ)} {f : CompactCurve Γ → ℂ}
    (h : CompactCurve.IsMeromorphic f) : CompactCurve.IsMeromorphic (-f) := by
  intro x
  obtain ⟨U, hx, g, k, hg, hk, he⟩ := h x
  refine ⟨U, hx, -g, k, isHolomorphicOn_neg hg, hk, fun y hy hyx => ?_⟩
  obtain ⟨n, e⟩ := he y hy hyx
  exact ⟨n, by simp [e, neg_div]⟩

/-- Constants are meromorphic. -/
lemma isMeromorphic_const {Γ : Subgroup SL(2, ℤ)} (c : ℂ) :
    CompactCurve.IsMeromorphic (fun _ : CompactCurve Γ => c) := fun _ =>
  ⟨Set.univ, trivial, fun _ => c, fun _ => 1, isHolomorphicOn_const isOpen_univ c,
    isHolomorphicOn_const isOpen_univ 1, fun _ _ _ => ⟨one_ne_zero, (div_one c).symm⟩⟩

/-- The germs of meromorphic functions on `X_Γ`, as a subring. -/
def meromorphicGerms (Γ : Subgroup SL(2, ℤ)) :
    Subring (Germ (cofinite : Filter (CompactCurve Γ)) ℂ) where
  carrier := {φ | ∃ f, CompactCurve.IsMeromorphic f ∧ Germ.ofFun f = φ}
  mul_mem' := by
    rintro _ _ ⟨f₁, h₁, rfl⟩ ⟨f₂, h₂, rfl⟩
    exact ⟨f₁ * f₂, (isMeromorphic_add_mul h₁ h₂).2, rfl⟩
  one_mem' := ⟨fun _ => 1, isMeromorphic_const 1, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f₁, h₁, rfl⟩ ⟨f₂, h₂, rfl⟩
    exact ⟨f₁ + f₂, (isMeromorphic_add_mul h₁ h₂).1, rfl⟩
  zero_mem' := ⟨fun _ => 0, isMeromorphic_const 0, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, h, rfl⟩
    exact ⟨-f, isMeromorphic_neg h, rfl⟩

/-- Characterisation item 2: every element of `K_Γ` is the germ of a meromorphic function on
`X_Γ` (the meromorphic germs are closed under `+` and `×`, so the closure adds nothing). -/
theorem modularFunctionField_eq_meromorphicGerms (Γ : Subgroup SL(2, ℤ)) :
    modularFunctionField Γ = meromorphicGerms Γ :=
  le_antisymm (Subring.closure_le.mpr fun _ h => h) fun _ h => Subring.subset_closure h

/-- No function equal to the indicator of `{Im τ > 1}` off a finite subset of `X_{1}` is
meromorphic (near `i` a quotient `g / h` is continuous off `i`, and the indicator jumps at every
`δ + i`, all but finitely many of which avoid the exceptional set). -/
lemma not_isMeromorphic_of_eq_indImGtOne_off_finite (f : CompactCurve ⊥ → ℂ)
    (hf : {y | f y ≠ liftBotX (Sum.elim indImGtOne fun _ => 0) y}.Finite) :
    ¬ CompactCurve.IsMeromorphic f := by
  intro hm
  obtain ⟨U, hxU, g, h, ⟨hU, -, hg⟩, ⟨-, -, hh⟩, hfgh⟩ :=
    hm (CompactCurve.mk ⊥ (ofUpperHalfPlane UpperHalfPlane.I))
  set W := (CompactCurve.mk ⊥ ∘ ofUpperHalfPlane) ⁻¹' U with hWdef
  have hW : IsOpen W := hU.preimage (continuous_quotient_mk'.comp continuous_ofUpperHalfPlane)
  have hinj : Function.Injective (CompactCurve.mk ⊥ ∘ ofUpperHalfPlane) :=
    compactCurve_mk_bot_injective.comp Sum.inl_injective
  set E := (CompactCurve.mk ⊥ ∘ ofUpperHalfPlane) ⁻¹' {y | f y ≠
    liftBotX (Sum.elim indImGtOne fun _ => 0) y} with hEdef
  have hE : E.Finite := hf.preimage hinj.injOn
  let c : ℝ → ℍ := fun s => ⟨s + Complex.I, by simp⟩
  have hc : Continuous c :=
    UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr (by
      show Continuous fun s : ℝ => (s : ℂ) + Complex.I
      fun_prop)
  have hcinj : Function.Injective c := fun s t h => by
    simpa [c] using congrArg UpperHalfPlane.re h
  have hc0 : c 0 = UpperHalfPlane.I := UpperHalfPlane.ext (by simp [c])
  obtain ⟨δ, ⟨hδW, hδE⟩, hδ⟩ : ∃ δ : ℝ, (c δ ∈ W ∧ c δ ∉ E) ∧ δ ≠ 0 :=
    ((((hc.tendsto 0).eventually (hW.mem_nhds (by rw [hc0]; exact hxU))).filter_mono
      nhdsWithin_le_nhds).and ((hE.preimage hcinj.injOn).eventually_cofinite_notMem.filter_mono
        (nhdsNE_le_cofinite 0)) |>.and self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : ℝ))
  have hne : c δ ≠ UpperHalfPlane.I := fun h' => hδ (by
    simpa [c] using congrArg UpperHalfPlane.re h')
  have hev : indImGtOne =ᶠ[𝓝 (c δ)] fun τ => g (CompactCurve.mk ⊥ (ofUpperHalfPlane τ)) /
      h (CompactCurve.mk ⊥ (ofUpperHalfPlane τ)) := by
    filter_upwards [hW.mem_nhds hδW, isOpen_compl_singleton.mem_nhds hne,
      hE.isClosed.isOpen_compl.mem_nhds hδE] with τ hτ hτI hτE
    exact (not_not.mp hτE).symm.trans
      (hfgh _ hτ fun e => hτI (Sum.inl_injective (compactCurve_mk_bot_injective e))).2
  have hcont : ContinuousAt (fun τ => g (CompactCurve.mk ⊥ (ofUpperHalfPlane τ)) /
      h (CompactCurve.mk ⊥ (ofUpperHalfPlane τ))) (c δ) := by
    refine ContinuousAt.div ?_ ?_ (hfgh _ hδW fun e => hne ?_).1
    · exact hg.continuousOn.continuousAt (hW.mem_nhds hδW)
    · exact hh.continuousOn.continuousAt (hW.mem_nhds hδW)
    · exact Sum.inl_injective (compactCurve_mk_bot_injective e)
  exact indImGtOne_not_continuousAt δ (hcont.congr hev.symm)

/-- Non-member: the germ on `X_{1}` of the indicator of `{Im τ > 1}` (`0` at the cusps) is not
in `K_{1}`: no function equal to it off a finite set is meromorphic. -/
theorem germ_indImGtOne_not_mem_modularFunctionField :
    Germ.ofFun (liftBotX (Sum.elim indImGtOne fun _ => 0)) ∉ modularFunctionField ⊥ := by
  rw [modularFunctionField_eq_meromorphicGerms]
  rintro ⟨f, hf, he⟩
  refine not_isMeromorphic_of_eq_indImGtOne_off_finite f ?_ hf
  exact eventually_cofinite.mp (Germ.coe_eq.mp he)

/-- The function `conj τ` on the image of `ℍ` in `X_{1}` (junk value `0` at the cusps). -/
def conjBotX : CompactCurve ⊥ → ℂ := liftBotX (Sum.elim (fun τ : ℍ => conj (τ : ℂ)) fun _ => 0)

/-- Non-instance separating holomorphic from continuous on `X_Γ`: on the image of `ℍ` in `X_{1}`
the function `conj τ` is continuous but not holomorphic. -/
theorem continuousOn_conjBotX_not_isHolomorphicOn :
    ContinuousOn conjBotX (CompactCurve.mk ⊥ '' Set.range ofUpperHalfPlane) ∧
      ¬ CompactCurve.IsHolomorphicOn (CompactCurve.mk ⊥ '' Set.range ofUpperHalfPlane)
        conjBotX := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
    refine ContinuousAt.continuousWithinAt
      (isOpenEmbedding_compactCurve_mk_bot.continuousAt_iff (g := conjBotX).mp ?_)
    exact isOpenEmbedding_ofUpperHalfPlane.continuousAt_iff.mp
      (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe).continuousAt
  · rintro ⟨-, -, h⟩
    have hmem : (CompactCurve.mk ⊥ ∘ ofUpperHalfPlane) ⁻¹'
        (CompactCurve.mk ⊥ '' Set.range ofUpperHalfPlane) ∈ 𝓝 UpperHalfPlane.I :=
      mem_of_superset univ_mem fun τ _ => ⟨_, ⟨τ, rfl⟩, rfl⟩
    have h' := (h UpperHalfPlane.I (mem_of_mem_nhds hmem)).mdifferentiableAt hmem
    change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => conj (τ : ℂ)) UpperHalfPlane.I at h'
    rw [UpperHalfPlane.mdifferentiableAt_iff] at h'
    refine not_differentiableAt_conj Complex.I (h'.congr_of_eventuallyEq ?_)
    filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex (z := Complex.I) (by simp)]
      with w hw
    simp only [Function.comp_apply] at hw ⊢
    rw [hw, id]

/-- Test, for `Γ = SL(2, ℤ)`: `e_τ = 1` for all but finitely many points of `X(1)` (here for
all of them). -/
theorem ramificationIndex_top_finite :
    {x : CompactCurve ⊤ | ∃ τ, CompactCurve.mk ⊤ τ = x ∧ ramificationIndex ⊤ τ ≠ 1}.Finite := by
  convert Set.finite_empty
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro τ _
  simp [ramificationIndex]

/-- `e_τ` only sees the image of `Γ` in `PSL(2, ℤ)`: `Γ` and `±Γ` have the same indices. -/
theorem ramificationIndex_sup_center (Γ : Subgroup SL(2, ℤ)) (τ : ExtendedUpperHalfPlane) :
    ramificationIndex (Γ ⊔ Subgroup.center SL(2, ℤ)) τ = ramificationIndex Γ τ := by
  simp only [ramificationIndex, sup_assoc, sup_idem]

/-- The cusp `∞` is ramified for `Γ(2)` (its width is `2`): `T` fixes `∞` but `T ∉ ±Γ(2)`. -/
theorem ramificationIndex_Gamma_two_infty_ne_one :
    ramificationIndex (Gamma 2) (cusp ∞) ≠ 1 := by
  have hc : Subgroup.center SL(2, ℤ) ≤ Gamma 2 := by
    intro γ hγ
    obtain ⟨r, hr, hγ⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hγ
    have hr' : r ^ 2 = 1 := by simpa using hr
    have h2 : ∀ x : ZMod 2, x ^ 2 = 1 → x = 1 := by decide
    have hr2 : (r : ZMod 2) = 1 :=
      h2 _ (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 2) hr')
    rw [Gamma_mem, ← hγ]
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    simp [hr2]
  rw [ramificationIndex, sup_eq_left.mpr hc, Ne, Subgroup.relIndex_eq_one]
  intro h
  have hT : ModularGroup.T ∈ MulAction.stabilizer SL(2, ℤ) (cusp ∞) := by
    rw [MulAction.mem_stabilizer_iff]
    show Sum.inr (Matrix.SpecialLinearGroup.mapGL ℚ ModularGroup.T • (∞ : OnePoint ℚ)) =
      Sum.inr (∞ : OnePoint ℚ)
    rw [OnePoint.smul_infty_eq_self_iff.mpr (by simp [ModularGroup.coe_T])]
  have := (Gamma_mem.mp (h hT)).2.1
  simp [ModularGroup.coe_T] at this

/-- The point `2i` of `ℍ` is unramified for `Γ(2)`: its stabiliser in `SL(2, ℤ)` is `{±1}`
(`a = d`, `b = -4c` and `a² + 4c² = 1` force `c = 0`), which lies in `±Γ(2)`. With
`ramificationIndex_Gamma_two_infty_ne_one`, `e_τ` depends on `τ`. -/
theorem ramificationIndex_Gamma_two_two_I :
    ramificationIndex (Gamma 2) (ofUpperHalfPlane ⟨2 * Complex.I, by simp⟩) = 1 := by
  rw [ramificationIndex, Subgroup.relIndex_eq_one]
  intro g hg
  refine Subgroup.mem_sup_right (Matrix.SpecialLinearGroup.mem_center_iff.mpr ?_)
  rw [MulAction.mem_stabilizer_iff] at hg
  have hτ := congrArg UpperHalfPlane.coe (Sum.inl_injective hg)
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hτ
  have hden : ((algebraMap ℤ ℝ (g 1 0) : ℂ) * (2 * Complex.I) +
      (algebraMap ℤ ℝ (g 1 1) : ℂ)) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    have h1 := congrArg Complex.re h0
    simp [this] at h1
    have hdet := Matrix.SpecialLinearGroup.det_coe g
    rw [Matrix.det_fin_two] at hdet
    simp [this, h1] at hdet
  have h := (div_eq_iff hden).mp hτ
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  have hdet := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at hdet
  have hb : g 0 1 = -4 * g 1 0 := by
    have : ((g 0 1 : ℤ) : ℝ) = ((-4 * g 1 0 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hd : g 1 1 = g 0 0 := by exact_mod_cast (by linarith : (g 1 1 : ℝ) = g 0 0)
  rw [hb, hd] at hdet
  have hc : g 1 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)]
  refine ⟨g 0 0, by simp [hc] at hdet; simpa [sq] using hdet, ?_⟩
  ext i j
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [hb, hc, hd]

end ModularCurve.Sanity

namespace AliasAgreement.SpaceC
open Set Topology
open scoped MatrixGroups

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-upper-half-plane. -/
theorem upperHalfPlane_agreement :
    range ((↑) : UpperHalfPlane → ℂ) = {z : ℂ | 0 < z.im} ∧
      IsOpenEmbedding ((↑) : UpperHalfPlane → ℂ) := by
  first
  | exact Aliases.SpaceC.upperHalfPlane_agreement
  | exact Aliases.SpaceC.upperHalfPlane_agreement ..
  | (apply Aliases.SpaceC.upperHalfPlane_agreement <;> assumption)

end AliasAgreement.SpaceC
