import Canon.NumberTheory.Automorphic.TraceFormula.Stabilization.Transfer

noncomputable section

open scoped DirectSum NNReal

open TraceFormula

namespace StabilizationTransferSanity

/-- Every linear form on `ℂ` is `δ 1 • id`. -/
theorem dual_eq_smul_id (δ : Module.Dual ℂ ℂ) : δ = δ 1 • LinearMap.id :=
  LinearMap.ext_ring (by simp)

/-- The single form `id` on `ℂ` is linearly independent. -/
theorem linearIndependent_id :
    LinearIndependent ℂ fun _ : Unit => (LinearMap.id : Module.Dual ℂ ℂ) :=
  LinearIndependent.of_subsingleton () fun h => one_ne_zero (LinearMap.congr_fun h 1)

/-- The levels `t` with one element at `t = 0` only. -/
abbrev Pt₁ (t : ℝ≥0) : Type := {_u : Unit // t = 0}

instance : Subsingleton (Σ t, Pt₁ t) :=
  ⟨by rintro ⟨a, ⟨⟨⟩, rfl⟩⟩ ⟨b, ⟨⟨⟩, rfl⟩⟩; rfl⟩

/-- The single character `id` at level `0` is linearly independent. -/
theorem linearIndependent_pt₁ :
    LinearIndependent ℂ fun _π : Σ t, Pt₁ t => (LinearMap.id : Module.Dual ℂ ℂ) :=
  LinearIndependent.of_subsingleton ⟨0, (), rfl⟩ fun h => one_ne_zero (LinearMap.congr_fun h 1)

/-- `D = ℂ · id ≤ ℂ^*` contains every form. -/
theorem mem_span_id (δ : Module.Dual ℂ ℂ) :
    δ ∈ Submodule.span ℂ (Set.range fun _ : Unit => (LinearMap.id : Module.Dual ℂ ℂ)) := by
  rw [dual_eq_smul_id δ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)

/-- `a ↦ 2a` on `ℂ`. -/
def twoEquiv : ℂ ≃ₗ[ℂ] ℂ := LinearEquiv.smulOfNeZero ℂ ℂ 2 two_ne_zero

/-- With `e = 2 •` and `N = 0`, the induced map sends the class of `1` to the class of `2`. -/
theorem quotientEndoscopicEquiv_mk_one :
    quotientEndoscopicEquiv twoEquiv ⊥ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk 2 := by
  change Submodule.Quotient.mk (twoEquiv 1) = _
  congr 1
  simp [twoEquiv]

/-- The induced map is `Submodule.Quotient.equiv`, sending `[a]` to `[a^E]`. -/
theorem quotientEndoscopicEquiv_mk {I IE : Type*} [AddCommGroup I] [Module ℂ I] [AddCommGroup IE]
    [Module ℂ IE] (e : I ≃ₗ[ℂ] IE) (N : Submodule ℂ I) (a : I) :
    quotientEndoscopicEquiv e N (Submodule.Quotient.mk a) =
        Submodule.Quotient.equiv N _ e rfl (Submodule.Quotient.mk a) ∧
      quotientEndoscopicEquiv e N (Submodule.Quotient.mk a) = Submodule.Quotient.mk (e a) :=
  ⟨rfl, by simp [quotientEndoscopicEquiv]⟩

/-- Two choices of auxiliary data, changing by `2` one way and `1/2` the other. -/
def τ₂ (c d : Bool) : ℂ →ₗ[ℂ] ℂ :=
  if c = d then LinearMap.id else if c then (1 / 2 : ℂ) • LinearMap.id else (2 : ℂ) • LinearMap.id

/-- `(1, 2)` is equivariant for `τ₂`. -/
theorem mem_equivariantTransferSpace_two :
    (fun c : Bool => if c then (2 : ℂ) else 1) ∈
      equivariantTransferSpace (SI := fun _ => ℂ) τ₂ := by
  simp only [equivariantTransferSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro c d
  cases c <;> cases d <;> norm_num [τ₂]

/-- `(1, 1)` is not equivariant for `τ₂`. -/
theorem one_not_mem_equivariantTransferSpace :
    (fun _ : Bool => (1 : ℂ)) ∉ equivariantTransferSpace (SI := fun _ => ℂ) τ₂ := by
  simp only [equivariantTransferSpace, Submodule.mem_iInf, LinearMap.mem_ker, not_forall]
  exact ⟨false, true, by norm_num [τ₂]⟩

/-- With one common Levi of two data and identity restrictions, `(1, 1)` is compatible. -/
theorem diag_mem_endoscopicImageSpace :
    DirectSum.lof ℂ Bool (fun _ => ℂ) false 1 + DirectSum.lof ℂ Bool (fun _ => ℂ) true 1 ∈
      endoscopicImageSpace (IE := fun _ : Bool => ℂ) (X := fun _ : Unit => ℂ) (fun _ => false)
        (fun _ => true) (fun _ => LinearMap.id) (fun _ => LinearMap.id) := by
  simp [endoscopicImageSpace, DirectSum.component.of]

/-- `(1, 0)` is not compatible. -/
theorem single_not_mem_endoscopicImageSpace :
    DirectSum.lof ℂ Bool (fun _ => ℂ) false 1 ∉
      endoscopicImageSpace (IE := fun _ : Bool => ℂ) (X := fun _ : Unit => ℂ) (fun _ => false)
        (fun _ => true) (fun _ => LinearMap.id) (fun _ => LinearMap.id) := by
  simp [endoscopicImageSpace, DirectSum.component.of]

/-- For the transfer `f' = 3f` on `ℂ` and `δ' = id`, `Δ_G(δ', γ) = 3`. -/
theorem distributionalTransferCoefficient_three :
    distributionalTransferCoefficient ((3 : ℂ) • LinearMap.id) ⊤ _ (fun _ => mem_span_id _)
      (Module.Basis.span linearIndependent_id) ⟨LinearMap.id, Submodule.mem_top⟩ () = 3 := by
  have h : (⟨((3 : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ).dualMap LinearMap.id, mem_span_id _⟩ :
      Submodule.span ℂ (Set.range fun _ : Unit => (LinearMap.id : Module.Dual ℂ ℂ))) =
      (3 : ℂ) • Module.Basis.span linearIndependent_id () := by
    apply Subtype.ext
    apply LinearMap.ext_ring
    simp
  show (Module.Basis.span linearIndependent_id).repr
    ⟨((3 : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ).dualMap LinearMap.id, mem_span_id _⟩ () = 3
  rw [h]
  simp only [map_smul, Module.Basis.repr_self]
  simp

/-- (29.10): `f'(δ') = Σ_γ Δ_G(δ', γ) f_G(γ)`. -/
theorem distributionalTransferCoefficient_expansion {H SI Γ : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup SI] [Module ℂ SI] (tr : H →ₗ[ℂ] SI) (SD : Submodule ℂ (Module.Dual ℂ SI))
    (D : Submodule ℂ (Module.Dual ℂ H)) (hD : ∀ δ : SD, tr.dualMap δ ∈ D)
    (b : Module.Basis Γ ℂ D) (δ : SD) (f : H) :
    (δ : Module.Dual ℂ SI) (tr f) = (distributionalTransferCoefficient tr SD D hD b δ).sum
      fun γ c => c * (b γ : Module.Dual ℂ H) f := by
  have h := congrArg ((Module.Dual.eval ℂ H f).comp D.subtype)
    (b.linearCombination_repr ⟨tr.dualMap δ, hD δ⟩)
  rw [Finsupp.linearCombination_apply, map_finsuppSum] at h
  simp at h
  exact h.symm

/-- Restricting `fst` along `inl : ℂ → ℂ × ℂ` gives `id ∈ D^E`. -/
theorem id_mem_endoscopicDistributions :
    LinearMap.id ∈ endoscopicDistributions (LinearMap.inl ℂ ℂ ℂ) (ℂ ∙ LinearMap.fst ℂ ℂ ℂ) :=
  Submodule.mem_map.2 ⟨_, Submodule.mem_span_singleton_self _, LinearMap.ext_ring (by simp)⟩

/-- A stable distribution supported off `I^E` (`snd` along `inl`) restricts to `0`: `D^E = 0`. -/
theorem endoscopicDistributions_snd_eq_bot :
    endoscopicDistributions (LinearMap.inl ℂ ℂ ℂ) (ℂ ∙ LinearMap.snd ℂ ℂ ℂ) = ⊥ := by
  rw [endoscopicDistributions, Submodule.map_span, Set.image_singleton,
    Submodule.span_singleton_eq_bot]
  exact LinearMap.ext_ring (by simp)

/-- `D^E` is the image `Submodule.map ι.dualMap SD`. -/
theorem endoscopicDistributions_eq_map {IE P : Type*} [AddCommGroup IE] [Module ℂ IE]
    [AddCommGroup P] [Module ℂ P] (ι : IE →ₗ[ℂ] P) (SD : Submodule ℂ (Module.Dual ℂ P)) :
    endoscopicDistributions ι SD = Submodule.map ι.dualMap SD :=
  rfl

/-- The standard basis of `ℂ × ℂ` is compatible with `SD = ℂ (1, 0)`. -/
theorem isStabilityCompatibleBasis_fst :
    IsStabilityCompatibleBasis (Submodule.span ℂ {((1 : ℂ), (0 : ℂ))}) (Module.Basis.finTwoProd ℂ)
      False (LinearMap.inl ℂ ℂ ℂ) (Module.Basis.singleton Unit ℂ) := by
  refine ⟨?_, False.elim⟩
  have : Module.Basis.finTwoProd ℂ ''
      {i | Module.Basis.finTwoProd ℂ i ∈ Submodule.span ℂ {((1 : ℂ), (0 : ℂ))}} =
      {((1 : ℂ), (0 : ℂ))} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨i, ⟨a, ha⟩, rfl⟩
      fin_cases i
      · simp
      · simp [Prod.ext_iff] at ha
    · rintro rfl
      exact ⟨0, ⟨1, by simp⟩, by simp⟩
  rw [this]

/-- The standard basis is not compatible with `SD = ℂ (1, 1)`: no basis vector is stable. -/
theorem not_isStabilityCompatibleBasis_diag :
    ¬ IsStabilityCompatibleBasis (ℂ ∙ ((1 : ℂ), (1 : ℂ))) (Module.Basis.finTwoProd ℂ) False
      (LinearMap.inl ℂ ℂ ℂ) (Module.Basis.singleton Unit ℂ) := by
  rintro ⟨h, -⟩
  have hempty : {i | Module.Basis.finTwoProd ℂ i ∈ ℂ ∙ ((1 : ℂ), (1 : ℂ))} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      Submodule.mem_span_singleton, not_exists]
    intro a ha
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    fin_cases i
    · simp at h1 h2
      rw [h1] at h2
      exact one_ne_zero h2
    · simp at h1 h2
      rw [h1] at h2
      exact zero_ne_one h2
  rw [hempty, Set.image_empty, Submodule.span_empty] at h
  have : ((1 : ℂ), (1 : ℂ)) ∈ (⊥ : Submodule ℂ (ℂ × ℂ)) := h ▸ Submodule.mem_span_singleton_self _
  simp at this

/-- `G` quasisplit: the image of `Δ*` under `2 •` is `{2}`, not the basis `{1}`. -/
theorem not_isStabilityCompatibleBasis_two :
    ¬ IsStabilityCompatibleBasis (⊤ : Submodule ℂ ℂ) (Module.Basis.singleton Unit ℂ) True
      ((2 : ℂ) • LinearMap.id) (Module.Basis.singleton Unit ℂ) := by
  rintro ⟨-, h⟩
  have h1 : (2 : ℂ) ∈ Set.range
      (((2 : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∘ Module.Basis.singleton Unit ℂ) := ⟨(), by simp⟩
  rw [(h trivial).2] at h1
  obtain ⟨i, -, hi⟩ := h1
  norm_num [Module.Basis.singleton_apply] at hi

/-- `(x, y) ↦ x + y` on `ℂ × ℂ`. -/
def addMap : ℂ × ℂ →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ

/-- `G` quasisplit, `ιs (x, y) = x + y`: both vectors of `Δ*` (the standard basis of `ℂ × ℂ`) go to
the basis vector `1` of `SD = ℂ`, so `Δ` is the image of `Δ*` but not its isomorphic image. -/
theorem not_isStabilityCompatibleBasis_addMap :
    ¬ IsStabilityCompatibleBasis (⊤ : Submodule ℂ ℂ) (Module.Basis.singleton Unit ℂ) True addMap
      (Module.Basis.finTwoProd ℂ) := by
  rintro ⟨-, h⟩
  have h01 : (addMap ∘ Module.Basis.finTwoProd ℂ) 0 = (addMap ∘ Module.Basis.finTwoProd ℂ) 1 := by
    simp [addMap]
  exact absurd ((h trivial).1 h01) (by decide)

/-- `Δ_{M_v}(ℓ', ·) = c δ_k` gives `r^{G'_v}_{M_v}(ℓ') = c r^{G_v}_{M_v}(k)`, with `D(k)` at `k`. -/
theorem unramifiedEndoscopicOrbitalIntegral_single {G : Type*} [Group G] [MeasurableSpace G]
    [TopologicalSpace G] [BorelSpace G] {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (L : Set ι) (Mₗ K : Subgroup G) (U : Set ι → Subgroup G)
    (Hc : Mₗ →* Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L))) {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℤ (P.leviCorootKernel L)) {A : G → Subgroup G}
    (μ : ∀ k, MeasureTheory.QuotientHaarData G (A k)) (D : G → ℝ) (k : G) (c : ℂ) :
    unramifiedEndoscopicOrbitalIntegral P L Mₗ K U Hc e μ D
        (fun _ : Unit => Finsupp.single k c) () =
      c * MeasureTheory.QuotientHaarData.unramifiedWeightedOrbitalIntegral P L Mₗ K U Hc e (μ k)
        (D k) k := by
  simp [unramifiedEndoscopicOrbitalIntegral, weightedOrbitalTransfer, Finsupp.sum_single_index]

/-- A zero transfer factor gives `0`. -/
theorem unramifiedEndoscopicOrbitalIntegral_zero {G : Type*} [Group G] [MeasurableSpace G]
    [TopologicalSpace G] [BorelSpace G] {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (L : Set ι) (Mₗ K : Subgroup G) (U : Set ι → Subgroup G)
    (Hc : Mₗ →* Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L))) {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℤ (P.leviCorootKernel L)) {A : G → Subgroup G}
    (μ : ∀ k, MeasureTheory.QuotientHaarData G (A k)) (D : G → ℝ) :
    unramifiedEndoscopicOrbitalIntegral P L Mₗ K U Hc e μ D (fun _ : Unit => 0) () = 0 := by
  simp [unramifiedEndoscopicOrbitalIntegral, weightedOrbitalTransfer]

/-- `T = 2 •`, `I^E_M(δ, f) = δ f`: `I^E_M(γ, f) = γ f / 2`, at `γ = f = 1` the value `1/2`. -/
theorem endoscopicInvariantDistribution_half :
    endoscopicInvariantDistribution twoEquiv (LinearMap.lsmul ℂ ℂ) 1 1 = 1 / 2 := by
  norm_num [endoscopicInvariantDistribution, twoEquiv, Units.smul_def]

/-- (29.15): `I^E_M(Tδ, f) = I^E_M(δ, f)`. -/
theorem endoscopicInvariantDistribution_apply {H DE D : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup DE] [Module ℂ DE] [AddCommGroup D] [Module ℂ D] (T : DE ≃ₗ[ℂ] D)
    (IE : DE →ₗ[ℂ] Module.Dual ℂ H) (δ : DE) :
    endoscopicInvariantDistribution T IE (T δ) = IE δ := by
  simp [endoscopicInvariantDistribution]

/-- The coordinate characters of `Fin 2 → ℂ`, the `i`-th at level `t = i`. -/
def Θ₂ (t : ℝ≥0) (i : {i : Fin 2 // ((i : ℕ) : ℝ≥0) = t}) : Module.Dual ℂ (Fin 2 → ℂ) :=
  LinearMap.proj i.1

/-- `F` is spanned by the characters at all levels `t`: both coordinates, levels `0` and `1`. -/
theorem spectralDistributions_eq_span :
    spectralDistributions Θ₂ =
      Submodule.span ℂ
        (Set.range fun i : Fin 2 => (LinearMap.proj i : Module.Dual ℂ (Fin 2 → ℂ))) := by
  unfold spectralDistributions
  congr 1
  ext x
  constructor
  · rintro ⟨⟨t, i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨_, i, rfl⟩, rfl⟩

/-- The sum of the level-`0` and level-`1` characters lies in `F`. -/
theorem proj_add_mem_spectralDistributions :
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 +
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1 ∈
      spectralDistributions Θ₂ :=
  add_mem (Submodule.subset_span ⟨⟨_, 0, rfl⟩, rfl⟩) (Submodule.subset_span ⟨⟨_, 1, rfl⟩, rfl⟩)

/-- `μ = id` on `ℝ`: `-1` lies at level `1`. -/
theorem neg_one_mem_parameterLevel : (-1 : ℝ) ∈ parameterLevel (fun x : ℝ => x) 1 := by
  simp [parameterLevel]

/-- `0` does not lie at level `1`. -/
theorem zero_not_mem_parameterLevel : (0 : ℝ) ∉ parameterLevel (fun x : ℝ => x) 1 := by
  simp [parameterLevel]

/-- `F = ℂ · id` contains every form. -/
theorem mem_spectralDistributions_pt₁ (δ : Module.Dual ℂ ℂ) :
    δ ∈ spectralDistributions (Pt := Pt₁) fun _ _ => LinearMap.id := by
  rw [dual_eq_smul_id δ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, (), rfl⟩, rfl⟩)

/-- For `f' = 3f` and the single character `id` at level `0`, `Δ(id, π) = 3`. -/
theorem spectralTransferCoefficient_three :
    spectralTransferCoefficient ((3 : ℂ) • LinearMap.id) ⊤ (fun _ _ => LinearMap.id)
      linearIndependent_pt₁ (fun _ => mem_spectralDistributions_pt₁ _)
      ⟨LinearMap.id, Submodule.mem_top⟩
      ⟨0, (), rfl⟩ = 3 := by
  have h : (⟨((3 : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ).dualMap LinearMap.id,
      mem_spectralDistributions_pt₁ _⟩ :
      spectralDistributions (Pt := Pt₁) fun _ _ => LinearMap.id) =
      (3 : ℂ) • Module.Basis.span linearIndependent_pt₁ ⟨0, (), rfl⟩ := by
    apply Subtype.ext
    apply LinearMap.ext_ring
    simp
  show (Module.Basis.span linearIndependent_pt₁).repr
    ⟨((3 : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ).dualMap LinearMap.id, mem_spectralDistributions_pt₁ _⟩
    ⟨0, (), rfl⟩ = 3
  rw [h]
  simp only [map_smul, Module.Basis.repr_self]
  simp

/-- `f'(φ') = Σ_π Δ(φ', π) f_G(π)`. -/
theorem spectralTransferCoefficient_expansion {H SI : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup SI] [Module ℂ SI] {Pt : ℝ≥0 → Type*} (tr : H →ₗ[ℂ] SI)
    (SF : Submodule ℂ (Module.Dual ℂ SI)) (Θ : ∀ t, Pt t → Module.Dual ℂ H)
    (hΘ : LinearIndependent ℂ fun π : Σ t, Pt t => Θ π.1 π.2)
    (hF : ∀ φ : SF, tr.dualMap φ ∈ spectralDistributions Θ) (φ : SF) (f : H) :
    (φ : Module.Dual ℂ SI) (tr f) =
      (spectralTransferCoefficient tr SF Θ hΘ hF φ).sum fun π c => c * Θ π.1 π.2 f := by
  rw [distributionalTransferCoefficient_expansion tr SF _ hF (Module.Basis.span hΘ) φ f]
  congr 1
  funext π c
  rw [Module.Basis.coe_span_apply]

/-- `p = id`: the basis vector `1` is the image of the parameter basis vector `1`. -/
theorem isParameterClassBasis_id :
    IsParameterClassBasis (𝔈 := Unit) (SF := fun _ => ℂ) (fun _ => LinearMap.id)
      (fun _ => Module.Basis.singleton Unit ℂ) (Module.Basis.singleton Unit ℂ) :=
  fun _ => ⟨(), (), by simp⟩

/-- `p = 2 •`: the basis vector `1` is not an image (only a multiple of one). -/
theorem not_isParameterClassBasis_two :
    ¬ IsParameterClassBasis (𝔈 := Unit) (SF := fun _ => ℂ) (fun _ => (2 : ℂ) • LinearMap.id)
      (fun _ => Module.Basis.singleton Unit ℂ) (Module.Basis.singleton Unit ℂ) := by
  intro h
  obtain ⟨_, _, h⟩ := h ()
  norm_num [Module.Basis.singleton_apply] at h

/-- `a(x) = x`, `μ = id` on `ℝ`: `-1 ∈ Φ_1` with `a(-1) ≠ 0`. -/
theorem neg_one_mem_unitarySupport :
    (-1 : ℝ) ∈ unitarySupport (fun x : ℝ => (x : ℂ)) (fun x : ℝ => x) 1 := by
  simp [unitarySupport, parameterLevel]

/-- `0` is at level `0` but `a(0) = 0`, so `0 ∉ Φ_0(G, V, ζ)`. -/
theorem zero_not_mem_unitarySupport :
    (0 : ℝ) ∉ unitarySupport (fun x : ℝ => (x : ℂ)) (fun x : ℝ => x) 0 := by
  simp [unitarySupport]

/-- `Φ^E_t(G, V, ζ) ⊆ supp a`. -/
theorem unitarySupport_subset_support {Φ X : Type*} [SeminormedAddCommGroup X] (a : Φ → ℂ)
    (μ : Φ → X) (t : ℝ≥0) : unitarySupport a μ t ⊆ Function.support a :=
  Set.inter_subset_left

/-- `I = 2 id` on `ℂ` has the expansion `a = 2` in the one character `id`. -/
theorem hasCharacterExpansion_two :
    HasCharacterExpansion ((2 : ℂ) • LinearMap.id)
      (fun _ : Unit => (LinearMap.id : Module.Dual ℂ ℂ)) fun _ => 2 := by
  intro f
  refine ⟨Set.toFinite _, ?_⟩
  rw [finsum_unique]
  simp

/-- `I = 0` is not `Σ_{n ∈ ℕ} 1 · f`: the sum is not finite. -/
theorem not_hasCharacterExpansion_const_one :
    ¬ HasCharacterExpansion (0 : Module.Dual ℂ ℂ) (fun _ : ℕ => LinearMap.id) fun _ => 1 := by
  intro h
  obtain ⟨hfin, -⟩ := h 1
  have : Function.support (fun _ : ℕ => (1 : ℂ) * (LinearMap.id : Module.Dual ℂ ℂ) 1) =
      Set.univ := by
    ext
    simp
  exact Set.infinite_univ (this ▸ hfin)

end StabilizationTransferSanity
