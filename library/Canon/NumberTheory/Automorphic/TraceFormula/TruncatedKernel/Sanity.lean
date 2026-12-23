import Canon.NumberTheory.Automorphic.TraceFormula.TruncatedKernel

noncomputable section

open Set MeasureTheory AutomorphicForm Matrix.GeneralLinearGroup

namespace TruncatedKernelSanity

theorem quotient_eq_one_of_le {G : Type*} [Group G] {K L : Subgroup G} (h : L ≤ K)
    (q : Quotient (QuotientGroup.rightRel (K.subgroupOf L))) : q = Quotient.mk _ 1 :=
  Quotient.inductionOn q fun _ => Quotient.sound (QuotientGroup.rightRel_apply.2
    (Subgroup.mem_subgroupOf.2 (h (SetLike.coe_mem _))))

theorem tsum_quotient_of_le {G : Type*} [Group G] {K L : Subgroup G} (h : L ≤ K)
    (f : Quotient (QuotientGroup.rightRel (K.subgroupOf L)) → ℂ) :
    ∑' q, f q = f (Quotient.mk _ 1) :=
  tsum_eq_single _ fun q hq => absurd (quotient_eq_one_of_le h q) hq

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

theorem parabolicProjection_empty {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (H : N) :
    b.parabolicProjection ∅ H = H := by
  simp [RootPairing.Base.parabolicProjection]

open Classical in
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

theorem corootInd_empty_gl2 (H : Fin 2 → ℝ) :
    (standardBase 2).corootConeIndicator ∅ H = if 0 < H 0 - H 1 then 1 else 0 := by
  unfold RootPairing.Base.corootConeIndicator
  by_cases h : 0 < H 0 - H 1
  · rw [if_pos h, if_pos fun i => by rw [fundamentalWeight_gl2]; linarith]
  · rw [if_neg h, if_neg fun h' => h (by
      have := h' ⟨i₀, notMem_empty _⟩; rw [fundamentalWeight_gl2] at this; linarith)]

theorem univ_not_subset_empty₂ : ¬ (univ : Set (standardBase 2).support) ⊆ ∅ :=
  fun h => empty_ne_univ (subset_empty_iff.1 h).symm

instance : IsEmpty (standardBase 1).support :=
  ⟨fun ⟨⟨⟨a, c⟩, h⟩, _⟩ => h (Subsingleton.elim a c)⟩

theorem set_eq_empty₁ (Θ : Set (standardBase 1).support) : Θ = ∅ := Set.eq_empty_of_isEmpty Θ

instance dualMeasurableSpace {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (S : Set ι) :
    MeasurableSpace (Module.Dual ℝ (P.rootVanishingSubspace S)) := ⊤

instance {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (S : Set ι) :
    MeasurableSingletonClass (Module.Dual ℝ (P.rootVanishingSubspace S)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `G = 𝔞₀ = ℝ²` written multiplicatively. -/
abbrev G₂ := Multiplicative (Fin 2 → ℝ)

instance : MeasurableSpace G₂ := ⊤

instance : MeasurableSingletonClass G₂ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `H₀ = toAdd`. -/
def H₂ : G₂ → Fin 2 → ℝ := Multiplicative.toAdd

/-- `P(ℚ) = 1` for every `P`. -/
abbrev triv₂ : Set (standardBase 2).support → Subgroup G₂ := fun _ => ⊥

theorem hH₂ : ∀ Θ, ∀ p ∈ triv₂ Θ, ∀ y, (standardBase 2).parabolicProjection Θ (H₂ (p * y)) =
    (standardBase 2).parabolicProjection Θ (H₂ y) := by
  rintro Θ p hp y; rw [Subgroup.mem_bot.1 hp, one_mul]

theorem hK₂ (K : Set (standardBase 2).support → G₂ → G₂ → ℂ) :
    ∀ Θ, ∀ p ∈ triv₂ Θ, ∀ y, K Θ (p * y) (p * y) = K Θ y y := by
  rintro Θ p hp y; rw [Subgroup.mem_bot.1 hp, one_mul]

open Classical in
/-- `K_G(x,x) = 5`, `K_{P₀}(x,x) = 2`, zero off the diagonal. -/
def K₂ (Θ : Set (standardBase 2).support) (x y : G₂) : ℂ :=
  if x = y then (if Θ = univ then 5 else 2) else 0

theorem K₂_univ (x : G₂) : K₂ univ x x = 5 := by simp [K₂]

theorem K₂_empty (x : G₂) : K₂ ∅ x x = 2 := by simp [K₂, empty_ne_univ]

/-- `ℤ/2`, written multiplicatively. -/
abbrev G₁ := Multiplicative (ZMod 2)

instance : MeasurableSpace G₁ := ⊤

instance : MeasurableSingletonClass G₁ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `G(ℚ) = P(ℚ) = G₁` (`GL(1)`: the only parabolic is `G`). -/
abbrev top₁ : Set (standardBase 1).support → Subgroup G₁ := fun _ => ⊤

/-- `H₀ = 0`. -/
def H0₁ : G₁ → Fin 1 → ℝ := fun _ => 0

theorem hH₁ : ∀ Θ, ∀ p ∈ top₁ Θ, ∀ y, (standardBase 1).parabolicProjection Θ (H0₁ (p * y)) =
    (standardBase 1).parabolicProjection Θ (H0₁ y) := fun _ _ _ _ => rfl

/-- `dΛ` the point mass at `0` on `i𝔞_P^*`, `GL(1)`. -/
abbrev dΛ₁ : ∀ Θ : Set (standardBase 1).support,
    Measure (Module.Dual ℝ ((rootPairing 1).rootVanishingSubspace (Subtype.val '' Θ))) :=
  fun _ => Measure.dirac 0

/-- `B_{P,χ} = {1}`. -/
def B₁ : Set (standardBase 1).support → Set (G₁ → ℂ) := fun _ => {fun _ => 1}

open Classical in
/-- `GL(1)`, `B = {1}`, `E = id`, `I = i·`: `K_{P,χ}(x,y) = i` (the `…CuspidalDatum` model). -/
theorem datumKernel₁ (ΘP : Set (standardBase 1).support) (x y : G₁) :
    datumKernel dΛ₁ ΘP B₁ (fun _ _ φ => φ) (fun _ _ φ => Complex.I • φ) x y = Complex.I := by
  rw [set_eq_empty₁ ΘP, datumKernel,
    Finset.sum_eq_single_of_mem ∅ ?_ fun Θ _ h => absurd (set_eq_empty₁ Θ) h,
    relativeMultiplicity_empty, Nat.cast_one, inv_one, one_mul, integral_dirac]
  · simp [B₁]
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Subset.rfl⟩

theorem hK₁ : ∀ Θ, ∀ p ∈ top₁ Θ, ∀ y,
    datumKernel dΛ₁ Θ B₁ (fun _ _ φ => φ) (fun _ _ φ => Complex.I • φ) (p * y) (p * y) =
      datumKernel dΛ₁ Θ B₁ (fun _ _ φ => φ) (fun _ _ φ => Complex.I • φ) y y := by
  intro Θ _ _ y; rw [datumKernel₁, datumKernel₁]

open Classical in
/-- `J(T) = max(α(T), 0)` on `𝔞₀ = ℝ²`, `α(T) = T₀ − T₁`. -/
def Jramp (T : Fin 2 → ℝ) : ℂ := if 0 < T 0 - T 1 then ((T 0 - T 1 : ℝ) : ℂ) else 0

theorem ramp_eventually_eq : ∃ d : ℝ, ∀ T : Fin 2 → ℝ,
    (∀ α : (standardBase 2).support, d < (rootPairing 2).toLinearMap ((rootPairing 2).root α.1) T) →
      MvPolynomial.eval
        (fun α : (standardBase 2).support =>
          ((rootPairing 2).toLinearMap ((rootPairing 2).root α.1) T : ℂ)) (MvPolynomial.X i₀) =
        Jramp T := by
  refine ⟨0, fun T hT => ?_⟩
  have h := hT i₀
  rw [gl2_root_apply] at h
  rw [MvPolynomial.eval_X, gl2_root_apply, Jramp, if_pos h]

/-- The extension `α(T)` of the ramp. -/
def extRamp : RegularPolynomialExtension (standardBase 2) Jramp :=
  ⟨MvPolynomial.X i₀, ramp_eventually_eq⟩

/-- With no proper parabolic (`Δ₀ = ∅`, compact quotient) `k^T(x) = K(x,x)` for
every `T`. Catalogue: nt-con-arthur-s-truncated-kernel. -/
theorem truncatedKernel_of_isEmpty {G : Type*} [Group G] {ι M N : Type*} [AddCommGroup M]
    [Module ℝ M] [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)
    [IsEmpty b.support] (H₀ : G → N) (Pℚ : Set b.support → Subgroup G)
    (K : Set b.support → G → G → ℂ) (hK hH) (T : N) (x : G) :
    truncatedKernel b H₀ Pℚ K hK hH T x = K univ x x := by
  unfold truncatedKernel
  rw [Finset.sum_eq_single univ (fun Θ _ h => absurd ((Set.eq_empty_of_isEmpty Θ).trans
    (Set.eq_empty_of_isEmpty univ).symm) h) fun h => absurd (Finset.mem_univ _) h]
  rw [compl_univ, ncard_empty, pow_zero, one_mul, tsum_quotient_of_le le_rfl]
  simp only [Quotient.lift_mk, OneMemClass.coe_one, one_mul, corootConeIndicator_univ,
    Complex.ofReal_one, mul_one]

/-- `GL(2)`, `P(ℚ) = 1`: `k^T(x) = K_G(x,x) − τ̂_{P₀}(H₀(x) − T) K_{P₀}(x,x)`; fails for the sign
`(−1)^{dim(A_0/A_P)}` and for `H₀(x) + T`. Catalogue: nt-con-arthur-s-truncated-kernel. -/
theorem truncatedKernel_gl2 (K : Set (standardBase 2).support → G₂ → G₂ → ℂ) (T : Fin 2 → ℝ)
    (x : G₂) : truncatedKernel (standardBase 2) H₂ triv₂ K (hK₂ K) hH₂ T x =
      K univ x x - ((standardBase 2).corootConeIndicator ∅ (H₂ x - T) : ℂ) * K ∅ x x := by
  unfold truncatedKernel
  rw [Fintype.sum_eq_add ∅ univ empty_ne_univ fun Θ h => set_cases_absurd Θ h]
  rw [tsum_quotient_of_le le_rfl, tsum_quotient_of_le le_rfl]
  simp only [Quotient.lift_mk, OneMemClass.coe_one, one_mul, corootConeIndicator_univ,
    parabolicProjection_empty, compl_empty, compl_univ, ncard_empty, ncard_univ, Nat.card_unique]
  push_cast
  ring

/-- Below `T` (`H₀(x) − T = (−1, 0)`) nothing is truncated: `k^T(x) = K(x,x) = 5`.
Catalogue: nt-con-arthur-s-truncated-kernel. -/
theorem truncatedKernel_gl2_below :
    truncatedKernel (standardBase 2) H₂ triv₂ K₂ (hK₂ K₂) hH₂ ![2, 0]
      (Multiplicative.ofAdd ![1, 0]) = 5 := by
  rw [truncatedKernel_gl2, corootInd_empty_gl2, if_neg (by simp [H₂]), K₂_univ]
  simp

/-- Above `T` (`H₀(x) − T = (1, 0)`) the `P₀`-term is subtracted: `k^T(x) = 5 − 2 = 3`.
Catalogue: nt-con-arthur-s-truncated-kernel. -/
theorem truncatedKernel_gl2_above :
    truncatedKernel (standardBase 2) H₂ triv₂ K₂ (hK₂ K₂) hH₂ ![2, 0]
      (Multiplicative.ofAdd ![3, 0]) = 3 := by
  rw [truncatedKernel_gl2, corootInd_empty_gl2, if_pos (by simp [H₂]; norm_num), K₂_univ,
    K₂_empty]
  norm_num

/-- `K_{P₀,G}(x,x) = K_G − K_{P₀} = 5 − 2 = 3` on `GL(2)`.
Catalogue: nt-def-the-alternating-sum-kernels-k-p1-p2-x-y-and-k-p1-p2. -/
theorem alternatingKernel_gl2 (x : G₂) :
    alternatingKernel (standardBase 2) ∅ univ K₂ x x = 3 := by
  rw [alternatingKernel, Finset.sum_filter,
    Fintype.sum_eq_add ∅ univ empty_ne_univ fun Θ h => set_cases_absurd Θ h,
    if_pos ⟨Subset.rfl, empty_subset _⟩, if_pos ⟨empty_subset _, Subset.rfl⟩, K₂_univ, K₂_empty]
  simp only [compl_empty, compl_univ, ncard_empty, ncard_univ, Nat.card_unique]
  norm_num

/-- `K_{P₀,P₀} = (−1)^{dim(A_0/A_G)} K_{P₀} = −2`: the sign is relative to `G`, not to `P₁`.
Catalogue: nt-def-the-alternating-sum-kernels-k-p1-p2-x-y-and-k-p1-p2. -/
theorem alternatingKernel_gl2_self (x : G₂) :
    alternatingKernel (standardBase 2) ∅ ∅ K₂ x x = -2 := by
  rw [alternatingKernel, Finset.sum_filter,
    Fintype.sum_eq_add ∅ univ empty_ne_univ fun Θ h => set_cases_absurd Θ h,
    if_pos ⟨Subset.rfl, Subset.rfl⟩, if_neg fun h => univ_not_subset_empty₂ h.2, K₂_empty]
  simp only [compl_empty, ncard_univ, Nat.card_unique]
  norm_num

/-- `P₁ = G ⊄ P₂ = P₀`: no `P` lies between, `K_{G,P₀} = 0`.
Catalogue: nt-def-the-alternating-sum-kernels-k-p1-p2-x-y-and-k-p1-p2. -/
theorem alternatingKernel_gl2_not_le (x y : G₂) :
    alternatingKernel (standardBase 2) univ ∅ K₂ x y = 0 := by
  rw [alternatingKernel, Finset.sum_filter,
    Fintype.sum_eq_add ∅ univ empty_ne_univ fun Θ h => set_cases_absurd Θ h,
    if_neg fun h => univ_not_subset_empty₂ h.1, if_neg fun h => univ_not_subset_empty₂ h.2,
    add_zero]

/-- `k_{P₀,G}(x) = K_{P₀,G}(x,x) = 3`.
Catalogue: nt-def-the-alternating-sum-kernels-k-p1-p2-x-y-and-k-p1-p2. -/
theorem alternatingDiagonalKernel_gl2 (x : G₂) :
    alternatingDiagonalKernel (standardBase 2) ∅ univ K₂ x = 3 := by
  rw [alternatingDiagonalKernel, alternatingKernel_gl2]

/-- `GL(1)`: `k^T_χ(x) = K_χ(x,x) = i` (no truncation without proper parabolics).
Catalogue: nt-def-the-component-k-t-x-of-the-truncated-kernel-and-its-decompos. -/
theorem truncatedDatumKernel_gl1 (T : Fin 1 → ℝ) (x : G₁) :
    truncatedDatumKernel (standardBase 1) H0₁ top₁ dΛ₁ B₁ (fun _ _ _ φ => φ)
      (fun _ _ φ => Complex.I • φ) hK₁ hH₁ T x = Complex.I := by
  rw [truncatedDatumKernel, truncatedKernel_of_isEmpty, datumKernel₁]

/-- `GL(2)`, `P(ℚ) = 1`: `k^T_χ(x) = K_χ(x,x) − τ̂_{P₀}(H₀(x) − T) K_{P₀,χ}(x,x)`; fails for the
untruncated `K_χ(x,x)`. Catalogue:
nt-def-the-component-k-t-x-of-the-truncated-kernel-and-its-decompos. -/
theorem truncatedDatumKernel_gl2
    (dΛ : ∀ Θ : Set (standardBase 2).support,
      Measure (Module.Dual ℝ ((rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ))))
    (B : Set (standardBase 2).support → Set (G₂ → ℂ))
    (Eis : Set (standardBase 2).support → ∀ Θ : Set (standardBase 2).support,
      ((rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ) →ₗ[ℝ] ℂ) → (G₂ → ℂ) → G₂ → ℂ)
    (I : ∀ Θ : Set (standardBase 2).support,
      ((rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ) →ₗ[ℝ] ℂ) → (G₂ → ℂ) → G₂ → ℂ)
    (T : Fin 2 → ℝ) (x : G₂) :
    truncatedDatumKernel (standardBase 2) H₂ triv₂ dΛ B Eis I
        (hK₂ fun Θ => datumKernel dΛ Θ B (Eis Θ) I) hH₂ T x =
      datumKernel dΛ univ B (Eis univ) I x x -
        ((standardBase 2).corootConeIndicator ∅ (H₂ x - T) : ℂ) *
          datumKernel dΛ ∅ B (Eis ∅) I x x := by
  rw [truncatedDatumKernel]
  exact truncatedKernel_gl2 _ T x

open Classical in
/-- The finite model `G = G(ℚ) = {±1}`, `P₀(ℚ) = 1` of `GL(2)`. -/
def signQ (Θ : Set (standardBase 2).support) : Subgroup ℤˣ := if Θ = univ then ⊤ else ⊥

theorem signQ_univ : signQ univ = ⊤ := if_pos rfl

theorem signQ_empty : signQ ∅ = ⊥ := if_neg empty_ne_univ

theorem hH_sign : ∀ Θ, ∀ p ∈ signQ Θ, ∀ y : ℤˣ,
    (standardBase 2).parabolicProjection Θ ((fun _ => 0 : ℤˣ → Fin 2 → ℝ) (p * y)) =
      (standardBase 2).parabolicProjection Θ ((fun _ => 0 : ℤˣ → Fin 2 → ℝ) y) :=
  fun _ _ _ _ => rfl

/-- In the finite model `k^T(1) = K_G(1,1) − τ̂_{P₀}(−T) (K_{P₀}(1,1) + K_{P₀}(−1,−1))`: the sum over
`P₀(ℚ)\G(ℚ)` has two terms. -/
theorem truncatedKernel_sign (K : Set (standardBase 2).support → ℤˣ → ℤˣ → ℂ)
    (hK : ∀ Θ, ∀ p ∈ signQ Θ, ∀ y, K Θ (p * y) (p * y) = K Θ y y) (T : Fin 2 → ℝ) :
    truncatedKernel (standardBase 2) (fun _ => 0) signQ K hK hH_sign T 1 = K univ 1 1 -
      ((standardBase 2).corootConeIndicator ∅ (-T) : ℂ) * (K ∅ 1 1 + K ∅ (-1) (-1)) := by
  unfold truncatedKernel
  rw [Fintype.sum_eq_add univ ∅ empty_ne_univ.symm fun Θ h => set_cases_absurd Θ h.symm,
    tsum_quotient_of_le le_rfl]
  obtain ⟨e, he⟩ : ∃ e : ℤˣ ≃ Quotient (QuotientGroup.rightRel ((signQ ∅).subgroupOf (signQ univ))),
      ∀ δ, e δ = Quotient.mk _ ⟨δ, signQ_univ ▸ Subgroup.mem_top δ⟩ :=
    ⟨Equiv.ofBijective _ ⟨fun δ ε h => by
        have h := QuotientGroup.rightRel_apply.1 (Quotient.exact h)
        rw [Subgroup.mem_subgroupOf, signQ_empty, Subgroup.mem_bot] at h
        exact (mul_inv_eq_one.1 h).symm, fun q => Quotient.inductionOn q fun δ => ⟨δ.1, rfl⟩⟩,
      fun _ => rfl⟩
  rw [← e.tsum_eq, tsum_fintype, show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
    Finset.sum_pair (by decide)]
  simp only [he, Quotient.lift_mk, OneMemClass.coe_one, mul_one, corootConeIndicator_univ, map_zero,
    zero_sub, compl_univ, ncard_empty, pow_zero, one_mul, compl_empty, ncard_univ,
    Nat.card_unique, pow_one, Complex.ofReal_one]
  ring

/-- The Eisenstein series `E^P_{P₀}(x,φ) = Σ_{δ ∈ P(ℚ)} φ(δx)` of each `P`. -/
def signSeries (Θ Θ₁ : Set (standardBase 2).support) :
    ((rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ₁) →ₗ[ℝ] ℂ) → (ℤˣ → ℂ) → ℤˣ → ℂ :=
  fun _ φ x => ∑ᶠ δ : signQ Θ, φ (δ * x)

/-- `B_{P₀,χ}` consists of the function with value one at `1` and zero at `−1`, `B_{G,χ}` is
empty. -/
def signB (Θ : Set (standardBase 2).support) : Set (ℤˣ → ℂ) := {φ | Θ = ∅ ∧ φ = Pi.single 1 1}

/-- `dΛ` the point mass at `0`. -/
abbrev dΛ₂ : ∀ Θ : Set (standardBase 2).support,
    Measure (Module.Dual ℝ ((rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ))) :=
  fun _ => Measure.dirac 0

open Classical in
/-- `K_{P,χ}(x,y) = (n_{P₀}^P)⁻¹ E(x,φ) conj(E(y,φ))` for the one function `φ` of `B_{P₀,χ}`. -/
theorem datumKernel_sign (Θ : Set (standardBase 2).support)
    (Eis : ∀ Θ : Set (standardBase 2).support,
      ((rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ) →ₗ[ℝ] ℂ) → (ℤˣ → ℂ) → ℤˣ → ℂ)
    (x y : ℤˣ) : datumKernel dΛ₂ Θ signB Eis (fun _ _ φ => φ) x y =
      ((standardBase 2).relativeMultiplicity ∅ Θ : ℂ)⁻¹ *
        (Eis ∅ (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ 0)) (Pi.single 1 1) x *
          starRingEnd ℂ (Eis ∅ (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ 0))
            (Pi.single 1 1) y)) := by
  rw [datumKernel, Finset.sum_eq_single_of_mem ∅ (by simp) fun Θ' _ h => ?_, integral_dirac]
  · congr 1
    exact tsum_eq_single (⟨Pi.single 1 1, rfl, rfl⟩ : signB ∅) fun φ h =>
      absurd (Subtype.ext φ.2.2) h
  · have : IsEmpty (signB Θ') := ⟨fun φ => h φ.2.1⟩
    simp

theorem signSeries_univ (Θ₁ : Set (standardBase 2).support) (l) (x : ℤˣ) :
    signSeries univ Θ₁ l (Pi.single 1 1) x = 1 := by
  have h := finsum_eq_single (fun δ : signQ univ => (Pi.single 1 1 : ℤˣ → ℂ) (δ * x))
    ⟨x⁻¹, signQ_univ ▸ Subgroup.mem_top _⟩ fun δ h => Pi.single_eq_of_ne
      (fun h' => h (Subtype.ext (eq_inv_of_mul_eq_one_left h'))) _
  rw [signSeries, h, inv_mul_cancel, Pi.single_eq_same]

theorem signSeries_empty (Θ₁ : Set (standardBase 2).support) (l) (φ : ℤˣ → ℂ) (x : ℤˣ) :
    signSeries ∅ Θ₁ l φ x = φ x := by
  have h (δ : signQ ∅) : δ = 1 := Subtype.ext (Subgroup.mem_bot.1 (signQ_empty.le δ.2))
  rw [signSeries, finsum_eq_single _ 1 fun δ h' => absurd (h δ) h', OneMemClass.coe_one, one_mul]

/-- The kernels of the finite model are invariant under `P(ℚ)`, as both series are. -/
theorem hK_sign : ∀ Θ, ∀ p ∈ signQ Θ, ∀ y,
    datumKernel dΛ₂ Θ signB (signSeries Θ) (fun _ _ φ => φ) (p * y) (p * y) =
      datumKernel dΛ₂ Θ signB (signSeries Θ) (fun _ _ φ => φ) y y := by
  intro Θ p hp y
  rcases set_cases Θ with rfl | rfl
  · rw [signQ_empty, Subgroup.mem_bot] at hp
    rw [hp, one_mul]
  · simp only [datumKernel_sign, signSeries_univ]

open Classical in
/-- `k^T_χ(1) = (n_{P₀}^G)⁻¹ − τ̂_{P₀}(−T)` in the finite model: `E^G_{P₀}(x,φ) = 1` for both `x`, and
`E^{P₀}_{P₀}(x,φ) = φ(x)`, so of the two cosets in `P₀(ℚ)\G(ℚ)` one counts.
Catalogue: nt-def-the-component-k-t-x-of-the-truncated-kernel-and-its-decompos. -/
theorem truncatedDatumKernel_sign (T : Fin 2 → ℝ) :
    truncatedDatumKernel (standardBase 2) (fun _ => 0) signQ dΛ₂ signB signSeries (fun _ _ φ => φ)
      hK_sign hH_sign T 1 = ((standardBase 2).relativeMultiplicity ∅ univ : ℂ)⁻¹ -
        (standardBase 2).corootConeIndicator ∅ (-T) := by
  rw [truncatedDatumKernel, truncatedKernel_sign]
  simp only [datumKernel_sign, signSeries_univ, signSeries_empty, relativeMultiplicity_empty]
  simp

open Classical in
/-- With the series of `G` in the kernels of every `P` both cosets count, and the kernel is another
one: `(n_{P₀}^G)⁻¹ − 2` in place of `(n_{P₀}^G)⁻¹ − 1` above `T = (−1, 0)`.
Catalogue: nt-def-the-component-k-t-x-of-the-truncated-kernel-and-its-decompos. -/
theorem truncatedDatumKernel_sign_ne :
    truncatedDatumKernel (standardBase 2) (fun _ => 0) signQ dΛ₂ signB (fun _ => signSeries univ)
        (fun _ _ φ => φ) (fun _ _ _ _ => by simp only [datumKernel_sign, signSeries_univ]) hH_sign
        ![-1, 0] 1 ≠
      truncatedDatumKernel (standardBase 2) (fun _ => 0) signQ dΛ₂ signB signSeries
        (fun _ _ φ => φ) hK_sign hH_sign ![-1, 0] 1 := by
  rw [truncatedDatumKernel_sign, truncatedDatumKernel, truncatedKernel_sign]
  simp only [datumKernel_sign, signSeries_univ, relativeMultiplicity_empty, corootInd_empty_gl2]
  norm_num

/-- No proper parabolic: `J^T = ∫ K(x,x) dx`, the untruncated trace, for every `T`.
Catalogue: nt-def-arthur-s-truncated-distribution-j-t. -/
theorem truncatedDistribution_of_isEmpty {G : Type*} [Group G] [MeasurableSpace G] {ι M N : Type*}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N}
    (b : P.Base) [IsEmpty b.support] (H₀ : G → N) (Pℚ : Set b.support → Subgroup G)
    (dx : Measure G) (K : Set b.support → G → G → ℂ) (hK hH) (T : N) :
    truncatedDistribution b H₀ Pℚ dx K hK hH T = ∫ x, K univ x x ∂dx := by
  simp only [truncatedDistribution, truncatedKernel_of_isEmpty]

/-- `GL(2)`, `dx` the point mass above `T`: `J^T = k^T = 3`, not `∫ K(x,x) = 5`.
Catalogue: nt-def-arthur-s-truncated-distribution-j-t. -/
theorem truncatedDistribution_gl2_above :
    truncatedDistribution (standardBase 2) H₂ triv₂ (Measure.dirac (Multiplicative.ofAdd ![3, 0]))
      K₂ (hK₂ K₂) hH₂ ![2, 0] = 3 := by
  rw [truncatedDistribution, integral_dirac, truncatedKernel_gl2_above]

/-- `GL(1)`, `dx` the point mass: `J^T_χ = k^T_χ(1) = i`.
Catalogue: nt-con-the-component-distributions-j-t-f-and-j-f. -/
theorem truncatedDatumDistribution_gl1 (T : Fin 1 → ℝ) :
    truncatedDatumDistribution (standardBase 1) H0₁ top₁ dΛ₁ B₁ (fun _ _ _ φ => φ)
      (fun _ _ φ => Complex.I • φ) (Measure.dirac 1) hK₁ hH₁ T = Complex.I := by
  rw [truncatedDatumDistribution, integral_dirac, truncatedDatumKernel_gl1]

/-- `GL(2)`, `dx` the point mass at `x₀`: `J^T_χ = K_χ(x₀,x₀) − τ̂_{P₀}(H₀(x₀) − T) K_{P₀,χ}(x₀,x₀)`;
fails for the untruncated `∫ K_χ(x,x) dx`.
Catalogue: nt-con-the-component-distributions-j-t-f-and-j-f. -/
theorem truncatedDatumDistribution_gl2
    (dΛ : ∀ Θ : Set (standardBase 2).support,
      Measure (Module.Dual ℝ ((rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ))))
    (B : Set (standardBase 2).support → Set (G₂ → ℂ))
    (Eis : Set (standardBase 2).support → ∀ Θ : Set (standardBase 2).support,
      ((rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ) →ₗ[ℝ] ℂ) → (G₂ → ℂ) → G₂ → ℂ)
    (I : ∀ Θ : Set (standardBase 2).support,
      ((rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ) →ₗ[ℝ] ℂ) → (G₂ → ℂ) → G₂ → ℂ)
    (T : Fin 2 → ℝ) (x₀ : G₂) :
    truncatedDatumDistribution (standardBase 2) H₂ triv₂ dΛ B Eis I (Measure.dirac x₀)
        (hK₂ fun Θ => datumKernel dΛ Θ B (Eis Θ) I) hH₂ T =
      datumKernel dΛ univ B (Eis univ) I x₀ x₀ -
        ((standardBase 2).corootConeIndicator ∅ (H₂ x₀ - T) : ℂ) *
          datumKernel dΛ ∅ B (Eis ∅) I x₀ x₀ := by
  rw [truncatedDatumDistribution, integral_dirac, truncatedDatumKernel_gl2]

/-- The ramp `max(α(T), 0)` has a regular polynomial extension (`α(T)`, agreeing for `α(T) > 0`);
fails if agreement is asked at every `T`.
Catalogue: nt-con-the-component-distributions-j-t-f-and-j-f. -/
theorem nonempty_ext_ramp : Nonempty (RegularPolynomialExtension (standardBase 2) Jramp) :=
  ⟨⟨MvPolynomial.X i₀, ramp_eventually_eq⟩⟩

/-- The agreement law has content: no extension of the ramp has polynomial `0`.
Catalogue: nt-con-the-component-distributions-j-t-f-and-j-f. -/
theorem ramp_poly_ne_zero (e : RegularPolynomialExtension (standardBase 2) Jramp) :
    e.poly ≠ 0 := by
  intro h0
  obtain ⟨d, hd⟩ := e.eventually_eq
  have ha : 0 < max d 0 + 1 := by linarith [le_max_right d 0]
  have key := hd ![max d 0 + 1, 0] fun α => by
    rw [gl2_root_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    linarith [le_max_left d 0]
  rw [h0, map_zero, Jramp, if_pos (by simpa using ha)] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at key
  exact ha.ne' (by exact_mod_cast key.symm)

/-- The value of the extension is `MvPolynomial.eval` of its polynomial at `α(T₀)`: for the ramp,
`eval_{α(T₀)} X_α`; fails for `J(T₀)` read off directly.
Catalogue: nt-con-the-component-distributions-j-t-f-and-j-f. -/
theorem value_ramp_eq_eval (T₀ : Fin 2 → ℝ) :
    extRamp.value T₀ = MvPolynomial.eval (fun _ => ((T₀ 0 - T₀ 1 : ℝ) : ℂ)) (MvPolynomial.X i₀) := by
  simp only [RegularPolynomialExtension.value, extRamp, MvPolynomial.eval_X, gl2_root_apply]

/-- At the non-regular `T₀ = (0, 1)` the extended value is `α(T₀) = −1`, while `J(T₀) = 0`.
Catalogue: nt-con-the-component-distributions-j-t-f-and-j-f. -/
theorem value_ramp : extRamp.value ![0, 1] = -1 := by
  rw [value_ramp_eq_eval, MvPolynomial.eval_X]
  simp

end TruncatedKernelSanity

