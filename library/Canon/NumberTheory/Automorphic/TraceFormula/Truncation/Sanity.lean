import Canon.NumberTheory.Automorphic.TraceFormula.Truncation

noncomputable section

open Set MeasureTheory AutomorphicForm Matrix.GeneralLinearGroup

namespace TruncationSanity

theorem quotient_eq_one_of_le {G : Type*} [Group G] {K L : Subgroup G} (h : L ≤ K)
    (q : Quotient (QuotientGroup.rightRel (K.subgroupOf L))) : q = Quotient.mk _ 1 :=
  Quotient.inductionOn q fun _ => Quotient.sound (QuotientGroup.rightRel_apply.2
    (Subgroup.mem_subgroupOf.2 (h (SetLike.coe_mem _))))

theorem tsum_quotient_of_le {G : Type*} [Group G] {K L : Subgroup G} (h : L ≤ K)
    (f : Quotient (QuotientGroup.rightRel (K.subgroupOf L)) → ℂ) :
    ∑' q, f q = f (Quotient.mk _ 1) :=
  tsum_eq_single _ fun q hq => absurd (quotient_eq_one_of_le h q) hq

theorem subsingleton_bot (G : Type*) [Group G] : Subsingleton (⊥ : Subgroup G) :=
  ⟨fun a c => Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 c.2).symm)⟩

theorem integral_dirac_bot {G : Type*} [Group G] [MeasurableSpace G]
    (f : (⊥ : Subgroup G) → ℂ) : ∫ n, f n ∂(Measure.dirac 1) = f 1 :=
  haveI := subsingleton_bot G
  integral_dirac' f 1 StronglyMeasurable.of_subsingleton_dom

theorem set_cases {S : Type*} [Subsingleton S] (Θ : Set S) : Θ = ∅ ∨ Θ = univ := by
  rcases Θ.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr (eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)

theorem set_cases_absurd {S : Type*} [Subsingleton S] {p : Prop} (Θ : Set S)
    (h : Θ ≠ ∅ ∧ Θ ≠ univ) : p :=
  (set_cases Θ).elim (fun e => absurd e h.1) (fun e => absurd e h.2)

theorem inv_subsingleton_apply {κ : Type*} [Subsingleton κ] {_f : Fintype κ} {_d : DecidableEq κ}
    (B : Matrix κ κ ℝ) (i₀ : κ) (h : B i₀ i₀ ≠ 0) (i j : κ) : B⁻¹ i j = (B i₀ i₀)⁻¹ := by
  have hB : B⁻¹ = Matrix.of fun _ _ => (B i₀ i₀)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    ext k l
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ i₀, Matrix.one_apply, Matrix.of_apply,
      Subsingleton.elim k i₀, Subsingleton.elim l i₀, if_pos rfl, inv_mul_cancel₀ h]
  rw [hB, Matrix.of_apply]

theorem corootConeIndicator_univ {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (H : N) :
    b.corootConeIndicator univ H = 1 := by
  unfold RootPairing.Base.corootConeIndicator
  exact if_pos fun i => absurd (mem_univ _) i.2

theorem relativeCorootConeIndicator_self {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ : Set b.support)
    (H : N) : b.relativeCorootConeIndicator Θ Θ H = 1 := by
  unfold RootPairing.Base.relativeCorootConeIndicator
  exact if_pos fun i hi => absurd i.2 hi

theorem parabolicProjection_empty {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (H : N) :
    b.parabolicProjection ∅ H = H := by
  simp [RootPairing.Base.parabolicProjection]

/-- The simple root `e₁^* − e₂^*` of `GL(2)`. -/
def i₀ : (standardBase 2).support :=
  ⟨⟨(0, 1), by decide⟩, by simp [standardBase]⟩

theorem eq_i₀ (i : (standardBase 2).support) : i = i₀ := by
  obtain ⟨⟨⟨a, c⟩, hac⟩, hi⟩ := i
  simp only [standardBase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  apply Subtype.ext; apply Subtype.ext
  fin_cases a <;> fin_cases c <;> simp_all [i₀]

instance : Unique (standardBase 2).support := ⟨⟨i₀⟩, eq_i₀⟩

theorem gl2_root_apply (i : (standardBase 2).support) (H : Fin 2 → ℝ) :
    (rootPairing 2).toLinearMap ((rootPairing 2).root i.1) H = H 0 - H 1 := by
  rw [eq_i₀ i]; rfl

theorem fundamentalWeight_gl2 (i : (standardBase 2).support) (H : Fin 2 → ℝ) :
    (rootPairing 2).toLinearMap ((standardBase 2).rootSpanFundamentalWeight i) H =
      (H 0 - H 1) / 2 := by
  simp only [RootPairing.Base.rootSpanFundamentalWeight, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [Fintype.sum_subsingleton _ i, inv_subsingleton_apply _ i (by simp), gl2_root_apply,
    RootPairing.Base.cartanMatrixIn_apply_same]
  ring

theorem weight_gl2 {_f : Fintype (univ : Set (standardBase 2).support)}
    {_d : DecidableEq (univ : Set (standardBase 2).support)}
    (i : (univ : Set (standardBase 2).support)) (H : Fin 2 → ℝ) :
    ∑ j : (univ : Set (standardBase 2).support),
      (((standardBase 2).cartanMatrixIn ℝ).submatrix Subtype.val Subtype.val)⁻¹ i j *
        (rootPairing 2).toLinearMap ((rootPairing 2).root j.1.1) H = (H 0 - H 1) / 2 := by
  rw [Fintype.sum_subsingleton _ i, inv_subsingleton_apply _ i (by simp), gl2_root_apply]
  simp only [Matrix.submatrix_apply, RootPairing.Base.cartanMatrixIn_apply_same]
  ring

theorem corootInd_empty_gl2 (H : Fin 2 → ℝ) :
    (standardBase 2).corootConeIndicator ∅ H = if 0 < H 0 - H 1 then 1 else 0 := by
  unfold RootPairing.Base.corootConeIndicator
  by_cases h : 0 < H 0 - H 1
  · rw [if_pos h, if_pos fun i => by rw [fundamentalWeight_gl2]; linarith]
  · rw [if_neg h, if_neg fun h' => h (by
      have := h' ⟨i₀, notMem_empty _⟩; rw [fundamentalWeight_gl2] at this; linarith)]

theorem relInd_empty_univ_gl2 (H : Fin 2 → ℝ) :
    (standardBase 2).relativeCorootConeIndicator ∅ univ H = if 0 < H 0 - H 1 then 1 else 0 := by
  unfold RootPairing.Base.relativeCorootConeIndicator
  by_cases h : 0 < H 0 - H 1
  · rw [if_pos h, if_pos fun i _ => by rw [weight_gl2]; linarith]
  · rw [if_neg h, if_neg fun h' => h (by
      have := h' ⟨i₀, mem_univ _⟩ (notMem_empty _); rw [weight_gl2] at this; linarith)]

/-- `G = 𝔞₀ = ℝ²` written multiplicatively. -/
abbrev G₂ := Multiplicative (Fin 2 → ℝ)

instance : MeasurableSpace G₂ := ⊤

/-- `H₀ = toAdd`. -/
def H₂ : G₂ → Fin 2 → ℝ := Multiplicative.toAdd

/-- `P(ℚ) = 1` and `N_P(𝔸) = 1` for every `P`. -/
abbrev triv₂ : Set (standardBase 2).support → Subgroup G₂ := fun _ => ⊥

/-- The point mass on `N_P(𝔸) = 1`. -/
def dn₂ : ∀ Θ, Measure (triv₂ Θ) := fun _ => Measure.dirac 1

theorem hφ₂ (φ : G₂ → ℂ) : ∀ Θ, ∀ p ∈ triv₂ Θ, ∀ y,
    ∫ n, φ (n * (p * y)) ∂dn₂ Θ = ∫ n, φ (n * y) ∂dn₂ Θ := by
  rintro Θ p hp y; rw [Subgroup.mem_bot.1 hp, one_mul]

theorem hH₂ : ∀ Θ, ∀ p ∈ triv₂ Θ, ∀ y, (standardBase 2).parabolicProjection Θ (H₂ (p * y)) =
    (standardBase 2).parabolicProjection Θ (H₂ y) := by
  rintro Θ p hp y; rw [Subgroup.mem_bot.1 hp, one_mul]

/-- The upper triangular Borel `P₀(ℚ) ⊆ GL(2, ℚ)`. -/
def borel : Subgroup (GL (Fin 2) ℚ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0}
  mul_mem' {g h} hg hh := by
    simp only [mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    rw [hg, hh]; ring
  one_mem' := by simp
  inv_mem' {g} hg := by
    simp only [mem_ofPred_eq] at *
    have e := Units.inv_mul g
    have h00 : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hg] using congrFun (congrFun e 0) 0
    have h10 : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) 1 0 * (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hg] using congrFun (congrFun e 1) 0
    exact (mul_eq_zero.1 h10).resolve_right (right_ne_zero_of_mul_eq_one h00)

open Classical in
/-- `P(ℚ)` for `GL(2)`: `G(ℚ) = GL(2, ℚ)`, `P₀(ℚ)` the Borel. -/
def Pgl : Set (standardBase 2).support → Subgroup (GL (Fin 2) ℚ) :=
  fun Θ => if Θ = univ then ⊤ else borel

theorem Pgl_univ : Pgl univ = ⊤ := if_pos rfl

theorem Pgl_empty : Pgl ∅ = borel := if_neg empty_ne_univ

/-- `w = (0 1; 1 0)`. -/
def w : GL (Fin 2) ℚ := mkOfDetNeZero !![0, 1; 1, 0] (by simp)

/-- `w ∈ G(ℚ)`. -/
def wq : Pgl univ := ⟨w, by rw [Pgl_univ]; exact Subgroup.mem_top w⟩

theorem w_notMem_borel : w ∉ borel := fun h => by
  have : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := h
  simp at this

/-- `ℤ/2`. -/
abbrev G₁ := Multiplicative (ZMod 2)

/-- `H(0) = 0`, `H(1) = 1`. -/
def H₁ (y : G₁) : ℝ := if Multiplicative.toAdd y = 0 then 0 else 1

instance : MeasurableSpace (Module.Dual ℝ ℝ) := ⊤

instance : MeasurableSingletonClass (Module.Dual ℝ ℝ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance : MeasurableSpace G₁ := ⊤

open Classical in
/-- `P(ℚ)` on `ℤ/2`: `G(ℚ) = ℤ/2`, `P₀(ℚ) = 1`. -/
def Pz : Set (standardBase 2).support → Subgroup G₁ := fun Θ => if Θ = univ then ⊤ else ⊥

/-- `N_P(𝔸) = 1` on `ℤ/2`. -/
abbrev trivz : Set (standardBase 2).support → Subgroup G₁ := fun _ => ⊥

/-- The point mass on `N_P(𝔸) = 1`. -/
def dnz : ∀ Θ, Measure (trivz Θ) := fun _ => Measure.dirac 1

/-- `H₀ = 0` on `ℤ/2`. -/
def Hz : G₁ → Fin 2 → ℝ := fun _ => 0

/-- `φ = 𝟙_{1}`: left `P₀(ℚ)`-invariant, not left `G(ℚ)`-invariant. -/
def φz (g : G₁) : ℂ := if g = 1 then 1 else 0

theorem Pz_empty : Pz ∅ = ⊥ := if_neg empty_ne_univ

theorem hφz : ∀ Θ ⊆ (∅ : Set (standardBase 2).support), ∀ p ∈ Pz Θ, ∀ y,
    ∫ n, φz (n * (p * y)) ∂dnz Θ = ∫ n, φz (n * y) ∂dnz Θ := by
  intro Θ hΘ p hp y
  rw [subset_empty_iff.1 hΘ, Pz_empty, Subgroup.mem_bot] at hp
  rw [hp, one_mul]

theorem hHz : ∀ Θ ⊆ (∅ : Set (standardBase 2).support), ∀ p ∈ Pz Θ, ∀ y,
    (standardBase 2).parabolicProjection Θ (Hz (p * y)) =
      (standardBase 2).parabolicProjection Θ (Hz y) := fun _ _ _ _ _ => rfl

theorem hH₁ : ∀ p ∈ (⊥ : Subgroup G₁), ∀ y, H₁ (p * y) = H₁ y := by
  rintro p hp y; rw [Subgroup.mem_bot.1 hp, one_mul]

theorem hΨ₁ : ∀ p ∈ (⊥ : Subgroup G₁), ∀ (l : ℝ →ₗ[ℝ] ℂ) (y : G₁),
    (fun _ _ => (1 : ℂ)) l (p * y) = (fun _ _ => (1 : ℂ)) l y := fun _ _ _ _ => rfl

/-- `G₁ ≃ P(ℚ)\G(ℚ)` for `P(ℚ) = 1`, `G(ℚ) = G₁`. -/
def cosetEquiv : G₁ ≃ Quotient (QuotientGroup.rightRel ((⊥ : Subgroup G₁).subgroupOf ⊤)) :=
  Equiv.ofBijective (fun g => Quotient.mk _ ⟨g, Subgroup.mem_top g⟩)
    ⟨fun g h e => by
      have := Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1 (Quotient.exact e))
      rw [Subgroup.mem_bot, Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_eq_one] at this
      exact this.symm,
    fun q => Quotient.inductionOn q fun a => ⟨a.1, rfl⟩⟩

theorem cosetEquiv_apply (g : G₁) : cosetEquiv g = Quotient.mk _ ⟨g, Subgroup.mem_top g⟩ := rfl

/-- `𝔞₀ = 𝔞_{P₀}` of `GL(2)`. -/
abbrev a0 :=
  (rootPairing 2).rootVanishingSubspace (Subtype.val '' (∅ : Set (standardBase 2).support))

theorem a0_eq_top : a0 = ⊤ := by simp [a0, RootPairing.rootVanishingSubspace]

/-- The simple reflection `s_α` on `𝔞₀`. -/
def sα : a0 ≃ₗ[ℝ] a0 :=
  ((rootPairing 2).coreflection i₀.1).ofSubmodules _ _ (by
    rw [a0_eq_top, Submodule.map_top, LinearEquiv.range])

/-- `Λ^T φ = φ` for `φ` with vanishing proper constant terms, `N_G = 1`. -/
theorem arthurTruncation_of_cuspidal {G : Type*} [Group G] [MeasurableSpace G] {ι M N : Type*}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N}
    (b : P.Base) (H₀ : G → N) (Pℚ Nu : Set b.support → Subgroup G) (dn : ∀ Θ, Measure (Nu Θ))
    (T : N) (φ : G → ℂ) (hφ hH)
    (hcusp : ∀ Θ, Θ ≠ univ → ∀ y, ∫ n, φ (n * y) ∂dn Θ = 0)
    (hG : ∀ y, ∫ n, φ (n * y) ∂dn univ = φ y) (x : G) :
    arthurTruncation b H₀ Pℚ Nu dn T φ hφ hH x = φ x := by
  unfold arthurTruncation
  rw [Finset.sum_eq_single univ _ fun h => absurd (Finset.mem_univ _) h]
  · rw [compl_univ, ncard_empty, pow_zero, one_mul, tsum_quotient_of_le le_rfl]
    simp only [Quotient.lift_mk, OneMemClass.coe_one, one_mul, hG, corootConeIndicator_univ,
      Complex.ofReal_one, mul_one]
  · intro Θ _ hΘ
    convert mul_zero _
    convert tsum_zero with q
    induction q using Quotient.inductionOn
    simp only [Quotient.lift_mk, hcusp Θ hΘ, zero_mul]

theorem arthurTruncation_model (T : Fin 2 → ℝ) (x : G₂) :
    arthurTruncation (standardBase 2) H₂ triv₂ triv₂ dn₂ T 1 (hφ₂ 1) hH₂ x =
      1 - ((standardBase 2).corootConeIndicator ∅ (H₂ x - T) : ℂ) := by
  unfold arthurTruncation
  rw [Fintype.sum_eq_add ∅ univ empty_ne_univ fun Θ h =>
    set_cases_absurd Θ h]
  rw [tsum_quotient_of_le le_rfl, tsum_quotient_of_le le_rfl]
  simp only [Quotient.lift_mk, OneMemClass.coe_one, one_mul, dn₂, integral_dirac_bot, Pi.one_apply,
    corootConeIndicator_univ, parabolicProjection_empty, compl_empty, compl_univ, ncard_empty,
    ncard_univ, Nat.card_unique]
  push_cast
  ring

/-- Below `T` (`H₀(x) − T = (−1, 0)`) the constant function survives: `Λ^T 1 = 1`. -/
theorem arthurTruncation_gl2_below :
    arthurTruncation (standardBase 2) H₂ triv₂ triv₂ dn₂ ![2, 0] 1 (hφ₂ 1) hH₂
      (Multiplicative.ofAdd ![1, 0]) = 1 := by
  rw [arthurTruncation_model, corootInd_empty_gl2, if_neg (by simp [H₂])]
  simp

/-- Above `T` (`H₀(x) − T = (1, 0)`) it is cut off: `Λ^T 1 = 0`. -/
theorem arthurTruncation_gl2_above :
    arthurTruncation (standardBase 2) H₂ triv₂ triv₂ dn₂ ![2, 0] 1 (hφ₂ 1) hH₂
      (Multiplicative.ofAdd ![3, 0]) = 0 := by
  rw [arthurTruncation_model, corootInd_empty_gl2, if_pos (by simp [H₂]; norm_num)]
  simp

open Classical in
/-- `Λ^{T,P₀}` is the constant term along `P₀`. -/
theorem partialTruncation_empty {G : Type*} [Group G] [MeasurableSpace G] {ι M N : Type*}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N}
    (b : P.Base) (H₀ : G → N) (Pℚ Nu : Set b.support → Subgroup G) (dn : ∀ Θ, Measure (Nu Θ))
    (T : N) (φ : G → ℂ) (hφ hH) (x : G) :
    partialTruncation b H₀ Pℚ Nu dn ∅ T φ hφ hH x = ∫ n, φ (n * x) ∂dn ∅ := by
  unfold partialTruncation
  refine (Finset.sum_eq_single ⟨∅, empty_subset _⟩
    (fun Θ _ hne => absurd (Subtype.ext (subset_empty_iff.1 Θ.2)) hne)
    (fun h => (h (Finset.mem_univ _)).elim)).trans ?_
  rw [Set.sdiff_self, ncard_empty, pow_zero, one_mul, tsum_quotient_of_le le_rfl]
  simp only [Quotient.lift_mk, OneMemClass.coe_one, one_mul, relativeCorootConeIndicator_self,
    Complex.ofReal_one, mul_one]

open Classical in
theorem partialTruncation_model (T : Fin 2 → ℝ) (x : G₂) :
    partialTruncation (standardBase 2) H₂ triv₂ triv₂ dn₂ univ T 1 (fun Θ _ => hφ₂ 1 Θ)
        (fun Θ _ => hH₂ Θ) x =
      1 - ((standardBase 2).relativeCorootConeIndicator ∅ univ (H₂ x - T) : ℂ) := by
  unfold partialTruncation
  refine (Fintype.sum_eq_add ⟨∅, subset_univ _⟩ ⟨univ, subset_univ _⟩
    (fun h => empty_ne_univ (congrArg Subtype.val h)) fun Θ h =>
      set_cases_absurd Θ.1 ⟨fun e => h.1 (Subtype.ext e), fun e => h.2 (Subtype.ext e)⟩).trans ?_
  rw [tsum_quotient_of_le le_rfl, tsum_quotient_of_le le_rfl]
  simp only [Quotient.lift_mk, OneMemClass.coe_one, one_mul, dn₂, integral_dirac_bot, Pi.one_apply,
    relativeCorootConeIndicator_self, parabolicProjection_empty, Set.sdiff_empty, Set.sdiff_self,
    ncard_empty, ncard_univ, Nat.card_unique]
  push_cast
  ring

/-- `Λ^{T,G} 1 = Λ^T 1 = 1` below `T`. -/
theorem partialTruncation_gl2_below :
    partialTruncation (standardBase 2) H₂ triv₂ triv₂ dn₂ univ ![2, 0] 1 (fun Θ _ => hφ₂ 1 Θ)
      (fun Θ _ => hH₂ Θ) (Multiplicative.ofAdd ![1, 0]) = 1 := by
  rw [partialTruncation_model, relInd_empty_univ_gl2, if_neg (by simp [H₂])]
  simp

/-- `Λ^{T,G} = Λ^T` on the `GL(2)` model, at every point and every `T`. -/
theorem partialTruncation_univ_eq_arthurTruncation (T : Fin 2 → ℝ) (x : G₂) :
    partialTruncation (standardBase 2) H₂ triv₂ triv₂ dn₂ univ T 1 (fun Θ _ => hφ₂ 1 Θ)
        (fun Θ _ => hH₂ Θ) x =
      arthurTruncation (standardBase 2) H₂ triv₂ triv₂ dn₂ T 1 (hφ₂ 1) hH₂ x := by
  rw [partialTruncation_model, arthurTruncation_model, relInd_empty_univ_gl2,
    corootInd_empty_gl2]

/-- `Λ^{T,P₀}` applies to `φ = 𝟙_{1}` on `ℤ/2` (`P₀(ℚ) = 1`, `G(ℚ) = ℤ/2`, `N = 1`), a function
on `P₀(ℚ)\G` that is not left `G(ℚ)`-invariant (the invariance of its constant term at `G`
fails), and returns it: `Λ^{T,P₀} 𝟙_{1}` is `1` at `1` and `0` at the other point. -/
theorem partialTruncation_indicator_P₀ (T : Fin 2 → ℝ) :
    partialTruncation (standardBase 2) Hz Pz trivz dnz ∅ T φz hφz hHz 1 = 1 ∧
      partialTruncation (standardBase 2) Hz Pz trivz dnz ∅ T φz hφz hHz
        (Multiplicative.ofAdd 1) = 0 ∧
      ¬ ∀ Θ, ∀ p ∈ Pz Θ, ∀ y, ∫ n, φz (n * (p * y)) ∂dnz Θ = ∫ n, φz (n * y) ∂dnz Θ := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [partialTruncation_empty, dnz, integral_dirac_bot]
    simp [φz]
  · rw [partialTruncation_empty, dnz, integral_dirac_bot]
    simp only [φz, OneMemClass.coe_one, one_mul]
    rw [if_neg (by decide)]
  · have := h univ (Multiplicative.ofAdd 1) (by simp [Pz]) 1
    rw [dnz, integral_dirac_bot, integral_dirac_bot] at this
    simp only [φz, OneMemClass.coe_one, one_mul, mul_one] at this
    rw [if_neg (by decide)] at this
    exact zero_ne_one this

/-- `F(P,P)` is every coset. -/
theorem essentialParabolicCosets_self {G : Type*} [Group G] {ι M N : Type*} [AddCommGroup M]
    [Module ℝ M] [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)
    (Pℚ : Set b.support → Subgroup G) (Θ : Set b.support) :
    essentialParabolicCosets b Pℚ Θ Θ = univ :=
  eq_univ_of_forall fun _ _ h1 h2 => (h2.2 h1).elim

/-- The big cell: `P₀(ℚ) w ∈ F(P₀, G)` for `GL(2, ℚ)`. -/
theorem essentialParabolicCosets_gl2_w :
    Quotient.mk _ wq ∈ essentialParabolicCosets (standardBase 2) Pgl ∅ univ := by
  intro Θ _ hΘ δ hδ hmem
  obtain rfl : Θ = ∅ := (set_cases Θ).resolve_right hΘ.ne
  have hw := Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1 (Quotient.exact hδ))
  rw [Pgl_empty] at hw hmem
  refine w_notMem_borel ?_
  simpa [wq] using borel.mul_mem hw hmem

/-- `P₀(ℚ) 1 ∉ F(P₀, G)`: it lies in `P₀(ℚ)`. -/
theorem one_notMem_essentialParabolicCosets_gl2 :
    Quotient.mk _ (1 : Pgl univ) ∉ essentialParabolicCosets (standardBase 2) Pgl ∅ univ :=
  fun h => h ∅ Subset.rfl (empty_ssubset.2 univ_nonempty) 1 rfl (one_mem _)

/-- `ψ` at the contour point `λ = 1 + iπ` (`dμ` the point mass at `π`), `ρ = 1`, `H = 1`,
`Ψ = 1`: `e^{(λ+ρ)(1)} = e^{2 + iπ} = −e²`. -/
theorem pseudoEisensteinSection_value :
    pseudoEisensteinSection (Measure.dirac (Real.pi • LinearMap.id)) (fun _ : G₁ => (1 : ℝ))
      LinearMap.id LinearMap.id (fun _ _ => 1) 1 = -Complex.exp 2 := by
  have key : ∀ z : ℂ, z = 2 + Real.pi * Complex.I → Complex.exp z * 1 = -Complex.exp 2 := by
    rintro z rfl; rw [mul_one, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  rw [pseudoEisensteinSection, integral_dirac]
  apply key
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply, smul_eq_mul, mul_one]
  push_cast
  ring

/-- On the real point `λ = Λ = 1` (`dμ` the point mass at `0`), `ρ = 1`, `H = 1`, `Ψ = 1`:
`ψ = e^{(Λ+ρ)(1)} = e²` (the shift by `ρ_P` is present). -/
theorem pseudoEisensteinSection_real :
    pseudoEisensteinSection (Measure.dirac 0) (fun _ : G₁ => (1 : ℝ))
      LinearMap.id LinearMap.id (fun _ _ => 1) 1 = Complex.exp 2 := by
  have key : ∀ z : ℂ, z = 2 → Complex.exp z * 1 = Complex.exp 2 := by
    rintro z rfl; rw [mul_one]
  rw [pseudoEisensteinSection, integral_dirac]
  apply key
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.zero_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring

/-- `Eψ = ψ` when `P(ℚ) = G(ℚ)`: one coset. -/
theorem pseudoEisensteinSeries_self {G 𝔞 : Type*} [Group G] [AddCommGroup 𝔞] [Module ℝ 𝔞]
    [MeasurableSpace (Module.Dual ℝ 𝔞)] (dμ : Measure (Module.Dual ℝ 𝔞)) (H : G → 𝔞)
    (ρ Λ : Module.Dual ℝ 𝔞) (Ψ : (𝔞 →ₗ[ℝ] ℂ) → G → ℂ) (Pℚ : Subgroup G) (hH hΨ) (x : G) :
    pseudoEisensteinSeries dμ H ρ Λ Ψ Pℚ Pℚ hH hΨ x = pseudoEisensteinSection dμ H ρ Λ Ψ x := by
  rw [pseudoEisensteinSeries, tsum_quotient_of_le le_rfl]
  show pseudoEisensteinSection dμ H ρ Λ Ψ (((1 : Pℚ) : G) * x) = _
  rw [OneMemClass.coe_one, one_mul]

/-- `Eψ(1) = ψ(0) + ψ(1) = e^0 + e^1` over `P(ℚ)\G(ℚ) = ℤ/2` (`Λ = 1`, `ρ = 0`, `Ψ = 1`). -/
theorem pseudoEisensteinSeries_value :
    pseudoEisensteinSeries (Measure.dirac 0) H₁ 0 LinearMap.id (fun _ _ => 1) ⊤ ⊥ hH₁ hΨ₁ 1 =
      1 + Complex.exp 1 := by
  rw [pseudoEisensteinSeries, ← cosetEquiv.tsum_eq, tsum_fintype,
    Fintype.sum_eq_add (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) (by decide)
      (fun x hx => absurd ((by decide : ∀ y : G₁, y = .ofAdd 0 ∨ y = .ofAdd 1) x) (by tauto))]
  simp [cosetEquiv_apply, pseudoEisensteinSection,
    integral_dirac, H₁]

/-- `E_P^P(x, φ, λ) = φ(x) e^{(λ+ρ_P)(H_P(x))}`: one coset. -/
theorem eisensteinSeries_self {G 𝔞 : Type*} [Group G] [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (Pℚ : Subgroup G) (H : G → 𝔞) (hH) (ρ : Module.Dual ℝ 𝔞) (ν : 𝔞 →ₗ[ℝ] ℂ) (φ : G → ℂ) (hφ)
    (x : G) :
    eisensteinSeries Pℚ Pℚ H hH ρ ν φ hφ x = φ x * Complex.exp (ν (H x) + ρ (H x)) := by
  rw [eisensteinSeries, tsum_quotient_of_le le_rfl]
  simp only [Quotient.lift_mk, OneMemClass.coe_one, one_mul]

open Classical in
/-- `n_{P₀}^{P₀} = 1`: `W^{M_{P₀}} = 1`. -/
theorem relativeMultiplicity_empty {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) : b.relativeMultiplicity ∅ ∅ = 1 := by
  unfold RootPairing.Base.relativeMultiplicity
  rw [Finset.sum_eq_single ∅
    (fun Θ hΘ hne => absurd (by simpa using hΘ) hne) (fun h => (h (by simp)).elim),
    Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun e e' => ?_⟩, ⟨⟨LinearEquiv.refl ℝ _, 1, one_mem _, fun H => rfl⟩⟩⟩
  obtain ⟨e, v, hv, he⟩ := e
  obtain ⟨e', v', hv', he'⟩ := e'
  simp only [image_empty, RootPairing.reflectionSubgroup, Subgroup.closure_empty,
    Subgroup.mem_bot] at hv hv'
  subst hv hv'
  exact Subtype.ext (LinearEquiv.ext fun H => Subtype.ext ((he H).trans (he' H).symm))

open Classical in
/-- `n_{P₀}^G ≠ 1` on `GL(2)`: `W^G` induces both `1` and `s_α` on `𝔞₀`, and no map `𝔞₀ ≃ 𝔞_G`. -/
theorem relativeMultiplicity_gl2_ne_one : (standardBase 2).relativeMultiplicity ∅ univ ≠ 1 := by
  unfold RootPairing.Base.relativeMultiplicity
  rw [Finset.filter_true_of_mem fun Θ _ => subset_univ Θ,
    Fintype.sum_eq_add ∅ univ empty_ne_univ fun Θ h =>
      set_cases_absurd Θ h]
  have hsα : RootPairing.weylGroup.ofIdx (rootPairing 2) i₀.1 ∈
      (rootPairing 2).reflectionSubgroup (Subtype.val '' (univ : Set (standardBase 2).support)) :=
    Subgroup.subset_closure (mem_image_of_mem _ ⟨i₀, mem_univ _, rfl⟩)
  have hempty : IsEmpty {e : a0 ≃ₗ[ℝ] (rootPairing 2).rootVanishingSubspace
      (Subtype.val '' (univ : Set (standardBase 2).support)) //
        ∃ v ∈ (rootPairing 2).reflectionSubgroup
          (Subtype.val '' (univ : Set (standardBase 2).support)),
      ∀ H, (e H : Fin 2 → ℝ) = RootPairing.Equiv.coweightEquiv _ _ v.1 H} := by
    refine ⟨fun ⟨e, v, _, he⟩ => ?_⟩
    have hm : (RootPairing.Equiv.coweightEquiv _ _ v.1).symm (Pi.single 0 1) ∈ a0 := by
      rw [a0_eq_top]; exact Submodule.mem_top
    have h2 := (e ⟨_, hm⟩).2
    rw [he, LinearEquiv.apply_symm_apply] at h2
    simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at h2
    have := h2 i₀.1 ⟨i₀, mem_univ _, rfl⟩
    rw [gl2_root_apply] at this
    simp at this
  rw [@Nat.card_of_isEmpty _ hempty, add_zero, Ne, Nat.card_eq_one_iff_unique]
  rintro ⟨hs, -⟩
  have hc : ((rootPairing 2).coroot i₀.1) ∈ a0 := by rw [a0_eq_top]; exact Submodule.mem_top
  have := congrArg (fun e : {e : a0 ≃ₗ[ℝ] a0 // ∃ v ∈ (rootPairing 2).reflectionSubgroup
      (Subtype.val '' (univ : Set (standardBase 2).support)),
      ∀ H, (e H : Fin 2 → ℝ) = RootPairing.Equiv.coweightEquiv _ _ v.1 H} =>
        ((e.1 ⟨_, hc⟩ : a0) : Fin 2 → ℝ) 0)
    (hs.elim ⟨LinearEquiv.refl ℝ _, 1, one_mem _, fun H => rfl⟩ ⟨sα, _, hsα, fun H => rfl⟩)
  simp only [LinearEquiv.refl_apply, sα, LinearEquiv.ofSubmodules_apply,
    RootPairing.coreflection_apply_self, Pi.neg_apply] at this
  have h0 : (rootPairing 2).coroot i₀.1 0 = 1 := by
    show (Pi.single (0 : Fin 2) (1 : ℝ) - Pi.single 1 1 : Fin 2 → ℝ) 0 = 1
    simp
  rw [h0] at this
  norm_num at this

end TruncationSanity

