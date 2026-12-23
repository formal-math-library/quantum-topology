import Canon.NumberTheory.Automorphic.Unramified.Satake
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

noncomputable section

open CategoryTheory MeasureTheory
open scoped InnerProductSpace RestrictedProduct Pointwise

namespace SatakeSanity

/-- Every representation on the line `ℂ` is irreducible. -/
theorem isIrreducible_complex {G : Type*} [Monoid G] (ρ : Representation ℂ G ℂ) :
    ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ ℂ)
    (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top a := (eq_bot_or_eq_top a.toSubmodule).imp
    (fun h => Subrepresentation.ext h) (fun h => Subrepresentation.ext h)

/-- The trivial representation on `ℂ` has nonzero `K`-invariants. -/
theorem invariants_trivial_ne_bot {G : Type*} [Group G] (K : Subgroup G) :
    Representation.invariants ((Representation.trivial ℂ G ℂ).comp K.subtype) ≠ ⊥ :=
  (Submodule.ne_bot_iff _).2 ⟨1, fun _ => rfl, one_ne_zero⟩

/-- In a nonarchimedean locally compact field, a unit of norm `1` has normalised absolute value
`1`: it maps a compact open ball `B` onto itself, so `μ(u • B) = μ(B)` for a Haar measure `μ`. -/
theorem distribHaarChar_eq_one_of_norm_eq_one {F : Type*} [NormedField F] [IsUltrametricDist F]
    [LocallyCompactSpace F] (u : Fˣ) (hu : ‖(u : F)‖ = 1) : distribHaarChar F u = 1 := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  obtain ⟨C, hCc, hC⟩ := exists_compact_mem_nhds (0 : F)
  obtain ⟨ε, hε, hεC⟩ := Metric.mem_nhds_iff.1 hC
  have hsC : Metric.closedBall (0 : F) (ε / 2) ⊆ C :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεC
  have hs : IsCompact (Metric.closedBall (0 : F) (ε / 2)) :=
    hCc.of_isClosed_subset Metric.isClosed_closedBall hsC
  have hso : IsOpen (Metric.closedBall (0 : F) (ε / 2)) :=
    IsUltrametricDist.isOpen_closedBall _ (by positivity)
  have hus : u • Metric.closedBall (0 : F) (ε / 2) = Metric.closedBall 0 (ε / 2) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Metric.mem_closedBall, Metric.mem_closedBall,
      dist_zero_right, dist_zero_right, Units.smul_def, smul_eq_mul, norm_mul,
      Units.val_inv_eq_inv_val, norm_inv, hu, inv_one, one_mul]
  have h := distribHaarChar_mul (μ := (Measure.addHaar : Measure F)) u
    (Metric.closedBall (0 : F) (ε / 2))
  rw [hus] at h
  have h0 : (Measure.addHaar : Measure F) (Metric.closedBall 0 (ε / 2)) ≠ 0 :=
    hso.measure_ne_zero _ ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have ht := hs.measure_lt_top (μ := (Measure.addHaar : Measure F)).ne
  exact_mod_cast (ENNReal.mul_eq_right h0 ht).1 h

/-- `x ↦ |x|^s` is multiplicative on `Fˣ`. -/
theorem cpow_distribHaarChar_mul {F : Type*} [NormedField F] [LocallyCompactSpace F] (s : ℂ)
    (x y : Fˣ) : ((distribHaarChar F (x * y) : ℝ) : ℂ) ^ s =
      ((distribHaarChar F x : ℝ) : ℂ) ^ s * ((distribHaarChar F y : ℝ) : ℂ) ^ s := by
  rw [map_mul, NNReal.coe_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]

/-- The discrete σ-algebra on `ℤ`, written multiplicatively. -/
instance : MeasurableSpace (Multiplicative ℤ) := ⊤

instance : MeasurableMul (Multiplicative ℤ) :=
  ⟨fun _ => measurable_from_top, fun _ => measurable_from_top⟩

/-- The non-unitary character `n ↦ 2ⁿ` of `ℤ` on `ℂ`. -/
def twoPow : Representation ℂ (Multiplicative ℤ) ℂ where
  toFun n := (2 : ℂ) ^ n.toAdd • LinearMap.id
  map_one' := by simp only [toAdd_one, zpow_zero, one_smul, Module.End.one_eq_id]
  map_mul' a b := by
    rw [toAdd_mul, zpow_add₀ two_ne_zero, mul_smul, Module.End.mul_eq_comp, LinearMap.comp_smul,
      LinearMap.smul_comp, LinearMap.id_comp, smul_comm]

/-- The Satake parameter `h ↦ ∫ h dμ` of the trivial representation on `ℂ`. -/
def trivialSatakeParameter {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) :
    Representation.SatakeParameter (Representation.trivial ℂ G ℂ) μ K where
  toFun h := ∫ g, (h : G → ℂ) g ∂μ
  invariants_ne_bot := invariants_trivial_ne_bot K
  integral_smul h v _ := by
    simp only [Representation.trivial_apply]
    exact integral_smul_const _ v

section LGroup

variable {E : Type} [CommRing E] {Γ Γ' : Type*} [Group Γ] [Group Γ']
  {N : CommAlgCat.{0} E ⥤ GrpCat.{0}} (act : Γ →* Aut N) (ι : Γ' →* Γ) (R : CommAlgCat.{0} E)

/-- The L-map `^L G_v → ^L G` is the identity on `Ĝ`. -/
theorem pullbackLMap_inl (n : N.obj R) :
    LanglandsDual.pullbackLMap act ι R (SemidirectProduct.inl n) = SemidirectProduct.inl n :=
  SemidirectProduct.map_inl _ _ _ n

/-- The L-map covers `ι` on the Galois/Weil factor. -/
theorem rightHom_pullbackLMap (x : LanglandsDual.SemidirectLGroup (act.comp ι) R) :
    SemidirectProduct.rightHom (LanglandsDual.pullbackLMap act ι R x) =
      ι (SemidirectProduct.rightHom x) := rfl

/-- For `ι` injective the L-map is an embedding. -/
theorem pullbackLMap_injective (hι : Function.Injective ι) :
    Function.Injective (LanglandsDual.pullbackLMap act ι R) := fun x y h => by
  have h1 := congrArg SemidirectProduct.left h
  have h2 := congrArg SemidirectProduct.right h
  exact SemidirectProduct.ext h1 (hι h2)

/-- Agreement with Mathlib's `SemidirectProduct.map` (`id` on `Ĝ`, `ι` on the base). -/
theorem pullbackLMap_eq_map :
    LanglandsDual.pullbackLMap act ι R = SemidirectProduct.map (MonoidHom.id _) ι fun _ => rfl :=
  rfl

end LGroup

/-- The restricted form sends `(g, σ)` to `g`. -/
theorem lGroupRestrict_inl_mul_inr {n Γ : Type*} [Fintype n] [DecidableEq n] [Group Γ]
    (g : GL n ℂ) (σ : Γ) :
    Matrix.GeneralLinearGroup.lGroupRestrict n Γ
      (SemidirectProduct.inl g * SemidirectProduct.inr σ) = g := by
  show (SemidirectProduct.inl g * SemidirectProduct.inr σ : GL n ℂ ⋊[1] Γ).left = g
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, MonoidHom.one_apply, SemidirectProduct.left_inr, MulAut.one_apply,
    mul_one]

/-- The restricted form is a retraction of `Ĝ ↪ ^L G`. -/
theorem lGroupRestrict_comp_inl {n Γ : Type*} [Fintype n] [DecidableEq n] [Group Γ] :
    (Matrix.GeneralLinearGroup.lGroupRestrict n Γ).comp SemidirectProduct.inl =
      MonoidHom.id (GL n ℂ) := rfl

/-- Agreement with Mathlib: the restricted form is the first projection after
`SemidirectProduct.mulEquivProd : GL(n, ℂ) ⋊[1] Γ ≃* GL(n, ℂ) × Γ`. -/
theorem lGroupRestrict_eq_fst_comp_mulEquivProd {n Γ : Type*} [Fintype n] [DecidableEq n]
    [Group Γ] : Matrix.GeneralLinearGroup.lGroupRestrict n Γ =
      (MonoidHom.fst (GL n ℂ) Γ).comp SemidirectProduct.mulEquivProd.toMonoidHom :=
  MonoidHom.ext fun _ => rfl

section GLn

variable {F : Type*} [NormedField F]

/-- `B ⊆ GL₂` is cut out by `g₂₁ = 0` (upper, not lower, triangular). -/
theorem mem_upperTriangular_two (g : GL (Fin 2) F) :
    g ∈ Matrix.GeneralLinearGroup.upperTriangular 2 F ↔
      (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
  refine ⟨fun h => h (show (0 : Fin 2) < 1 by decide), fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp_all only [Fin.isValue, Fin.zero_eta, Fin.mk_one, id_eq, lt_self_iff_false, not_lt_zero,
      zero_lt_one]

/-- For `n = 1` the Borel subgroup is all of `GL₁`. -/
theorem upperTriangular_one : Matrix.GeneralLinearGroup.upperTriangular 1 F = ⊤ :=
  eq_top_iff.2 fun _ _ i j hij => absurd hij (by
    simp only [id_eq, Subsingleton.elim i j, lt_self_iff_false, not_false_eq_true])

variable [IsUltrametricDist F] [LocallyCompactSpace F]

/-- On `GL₁` the character is `|b|^λ` (`b₀₀ = det b`, `|·|` normalised), with no `ρ`-shift. -/
theorem unramifiedBorelCharacter_one (ν : Fin 1 → ℂ)
    (b : Matrix.GeneralLinearGroup.upperTriangular 1 F) :
    Matrix.GeneralLinearGroup.unramifiedBorelCharacter 1 F ν b =
      ((distribHaarChar F (Matrix.GeneralLinearGroup.det (b : GL (Fin 1) F)) : ℝ) : ℂ) ^ ν 0 := by
  have e : ∀ h, Units.mk0 (((b : GL (Fin 1) F) : Matrix (Fin 1) (Fin 1) F) 0 0) h =
      Matrix.GeneralLinearGroup.det (b : GL (Fin 1) F) := fun _ => Units.ext (by
    rw [Units.val_mk0, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one])
  simp only [Matrix.GeneralLinearGroup.unramifiedBorelCharacter, Fin.prod_univ_one, e,
    Fin.val_zero, Nat.cast_one, Nat.cast_zero, sub_self, zero_div, add_zero, sub_zero]

/-- On `GL₂` at `λ = 0` the character is `δ_B^{1/2}(b) = |b₁₁|^{1/2} |b₂₂|^{-1/2}`, with `|·|` the
normalised absolute value: catches the opposite `ρ`-shift and an unnormalised absolute value. -/
theorem unramifiedBorelCharacter_two_zero (b : Matrix.GeneralLinearGroup.upperTriangular 2 F)
    (u₀ u₁ : Fˣ) (h₀ : ((b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 = u₀)
    (h₁ : ((b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 = u₁) :
    Matrix.GeneralLinearGroup.unramifiedBorelCharacter 2 F 0 b =
      ((distribHaarChar F u₀ : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ((distribHaarChar F u₁ : ℝ) : ℂ) ^ (-1 / 2 : ℂ) := by
  have e₀ : ∀ h, Units.mk0 (((b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0) h = u₀ :=
    fun _ => Units.ext h₀
  have e₁ : ∀ h, Units.mk0 (((b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1) h = u₁ :=
    fun _ => Units.ext h₁
  simp only [Matrix.GeneralLinearGroup.unramifiedBorelCharacter, Fin.prod_univ_two, e₀, e₁,
    Pi.zero_apply, zero_add, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, sub_zero]
  congr 2 <;> ring

/-- The `GL₁` vector `g ↦ |g₀₀|^{λ_0}` (`g₀₀ = det g`) of `I_B(1_λ)`: it transforms under
`B = GL₁` by `1_λ`, and is fixed on the right by the open subgroup `{g | ‖g₀₀‖ = 1}`. -/
def glOneVector (ν : Fin 1 → ℂ) :
    (Matrix.GeneralLinearGroup.upperTriangular 1 F).smoothInducedSpace
      (Matrix.GeneralLinearGroup.unramifiedBorelCharacter 1 F ν) :=
  ⟨fun g => ((distribHaarChar F (Matrix.GeneralLinearGroup.det g) : ℝ) : ℂ) ^ ν 0,
    fun p g => by
      beta_reduce
      rw [unramifiedBorelCharacter_one, map_mul, cpow_distribHaarChar_mul],
    { carrier := {g | ‖((Matrix.GeneralLinearGroup.det g : Fˣ) : F)‖ = 1}
      one_mem' := by
        change ‖((Matrix.GeneralLinearGroup.det 1 : Fˣ) : F)‖ = 1
        rw [map_one, Units.val_one, norm_one]
      mul_mem' := fun {a b} ha hb => by
        change ‖((Matrix.GeneralLinearGroup.det (a * b) : Fˣ) : F)‖ = 1
        rw [map_mul, Units.val_mul, norm_mul,
          show ‖((Matrix.GeneralLinearGroup.det a : Fˣ) : F)‖ = 1 from ha,
          show ‖((Matrix.GeneralLinearGroup.det b : Fˣ) : F)‖ = 1 from hb, mul_one]
      inv_mem' := fun {a} ha => by
        change ‖((Matrix.GeneralLinearGroup.det a⁻¹ : Fˣ) : F)‖ = 1
        rw [map_inv, Units.val_inv_eq_inv_val, norm_inv,
          show ‖((Matrix.GeneralLinearGroup.det a : Fˣ) : F)‖ = 1 from ha, inv_one] },
    show IsOpen {g : GL (Fin 1) F | ‖((Matrix.GeneralLinearGroup.det g : Fˣ) : F)‖ = 1} by
      have hc : Continuous fun g : GL (Fin 1) F =>
          ((Matrix.GeneralLinearGroup.det g : Fˣ) : F) := by
        simp only [Matrix.GeneralLinearGroup.val_det_apply]
        exact Units.continuous_val.matrix_det
      simpa only [Set.preimage, mem_sphere_zero_iff_norm] using
        (IsUltrametricDist.isOpen_sphere (0 : F) one_ne_zero).preimage hc,
    fun g u hu => by
      beta_reduce
      rw [map_mul, cpow_distribHaarChar_mul, distribHaarChar_eq_one_of_norm_eq_one _ hu,
        NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow, mul_one]⟩

/-- The `GL₁` vector is nonzero (its value at `1` is `1`), so `I_B(1_λ) ≠ 0` for `GL₁`: catches a
smoothness condition that is not met by unramified characters (as for archimedean `F`). -/
theorem glOneVector_ne_zero (ν : Fin 1 → ℂ) : glOneVector (F := F) ν ≠ 0 := fun h => by
  have := congrArg (fun f : (Matrix.GeneralLinearGroup.upperTriangular 1 F).smoothInducedSpace
    (Matrix.GeneralLinearGroup.unramifiedBorelCharacter 1 F ν) => (f : GL (Fin 1) F → ℂ) 1) h
  simp only [glOneVector, map_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow,
    ZeroMemClass.coe_zero, Pi.zero_apply, one_ne_zero] at this

/-- For `GL₁`: `I_B(1_λ)` is the character `|·|^λ`, i.e. `π(h)` acts on the
vector `g ↦ |g₀₀|^{λ_0}` by the scalar `|h₀₀|^{λ_0}`: catches inducing from `1_{-λ}` and an
unnormalised absolute value. -/
theorem unramifiedPrincipalSeriesGL_glOneVector (ν : Fin 1 → ℂ) (h : GL (Fin 1) F) :
    Matrix.GeneralLinearGroup.unramifiedPrincipalSeriesGL 1 F ν h (glOneVector ν) =
      ((distribHaarChar F (Matrix.GeneralLinearGroup.det h) : ℝ) : ℂ) ^ ν 0 • glOneVector ν :=
  Subtype.ext (funext fun x => by
    show ((distribHaarChar F (Matrix.GeneralLinearGroup.det (x * h)) : ℝ) : ℂ) ^ ν 0 = _
    rw [map_mul, cpow_distribHaarChar_mul, mul_comm]
    rfl)

/-- `G(F)` acts by right, not left, translation: `(π(h) φ)(x) = φ(x h)`. -/
theorem unramifiedPrincipalSeriesGL_apply (n : ℕ) (ν : Fin n → ℂ) (h x : GL (Fin n) F)
    (f : (Matrix.GeneralLinearGroup.upperTriangular n F).smoothInducedSpace
      (Matrix.GeneralLinearGroup.unramifiedBorelCharacter n F ν)) :
    (Matrix.GeneralLinearGroup.unramifiedPrincipalSeriesGL n F ν h f : GL (Fin n) F → ℂ) x =
      (f : GL (Fin n) F → ℂ) (x * h) := rfl

/-- Vectors of `I_B(1_λ)` transform on the left under `B` by `1_{v,λ} δ_B^{1/2}`. -/
theorem unramifiedPrincipalSeriesGL_mul_left (n : ℕ) (ν : Fin n → ℂ) (h : GL (Fin n) F)
    (f : (Matrix.GeneralLinearGroup.upperTriangular n F).smoothInducedSpace
      (Matrix.GeneralLinearGroup.unramifiedBorelCharacter n F ν))
    (b : Matrix.GeneralLinearGroup.upperTriangular n F) (x : GL (Fin n) F) :
    (Matrix.GeneralLinearGroup.unramifiedPrincipalSeriesGL n F ν h f : GL (Fin n) F → ℂ)
        (b * x) = Matrix.GeneralLinearGroup.unramifiedBorelCharacter n F ν b *
      (Matrix.GeneralLinearGroup.unramifiedPrincipalSeriesGL n F ν h f : GL (Fin n) F → ℂ) x :=
  (Matrix.GeneralLinearGroup.unramifiedPrincipalSeriesGL n F ν h f).2.1 b x

end GLn

/-- For `G` compact and `K = G`, `H(G, K)` is the constant functions: catches one-sided
invariance. -/
theorem mem_sphericalHeckeAlgebra_top {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (f : G → ℂ) :
    f ∈ (⊤ : Subgroup G).sphericalHeckeAlgebra ℂ ↔ ∀ g, f g = f 1 := by
  refine ⟨fun h g => by simpa using h.2.1 g trivial 1, fun h => ⟨⟨?_, ⊤, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact isCompact_univ.of_isClosed_subset (isClosed_tsupport f) (Set.subset_univ _)
  · rw [Subgroup.coe_top]; exact isOpen_univ
  · intro g k _; rw [h, h g]
  · intro k _ g; rw [h, h g]
  · intro k _ g; rw [h, h g]

/-- On the discrete group `ℤ`, the constant `1` is not in `H(ℤ, 1)`: no compact support. -/
theorem one_not_mem_sphericalHeckeAlgebra :
    (1 : Multiplicative ℤ → ℂ) ∉ (⊥ : Subgroup (Multiplicative ℤ)).sphericalHeckeAlgebra ℂ := by
  intro h
  have hs : Function.support (1 : Multiplicative ℤ → ℂ) = Set.univ :=
    Set.eq_univ_of_forall fun _ => one_ne_zero
  have hc : IsCompact (Set.univ : Set (Multiplicative ℤ)) := by
    simpa only [HasCompactSupport, tsupport, hs, closure_univ] using h.1.1
  exact Set.infinite_univ hc.finite_of_discrete

/-- At trivial level `K_v = 1` (one place, `G_v = ℤ`), `1_{1}` lies in `H_S`. -/
theorem indicator_mem_heckeAlgebra :
    ({1} : Set (Πʳ _ : Unit, [Multiplicative ℤ, (⊥ : Subgroup (Multiplicative ℤ))])).indicator 1 ∈
      RestrictedProduct.heckeAlgebra (fun _ : Unit => Multiplicative ℤ) (fun _ => ⊥) ℂ := by
  have e : ∀ y : Πʳ _ : Unit, [Multiplicative ℤ, (⊥ : Subgroup (Multiplicative ℤ))],
      (∀ i, y i ∈ (⊥ : Subgroup (Multiplicative ℤ))) → y = 1 := fun y hy =>
    DFunLike.ext y 1 fun i => Subgroup.mem_bot.1 (hy i)
  refine ⟨⟨HasCompactSupport.intro isCompact_singleton fun x hx => Set.indicator_of_notMem hx _,
    RestrictedProduct.productSubgroup _ _,
    RestrictedProduct.isOpen_forall_mem fun _ => isOpen_discrete _, fun g k hk => ?_⟩,
    fun k hk g => ?_, fun k hk g => ?_⟩
  · rw [e k hk, mul_one]
  · rw [e k hk, one_mul]
  · rw [e k hk, mul_one]

/-- At full level `K_v = G_v = ℤ` (one place), the compactly supported `1_{1}` is not in `H_S`: it
is not `∏ K_v`-invariant. -/
theorem indicator_notMem_heckeAlgebra :
    ({1} : Set (Πʳ _ : Unit, [Multiplicative ℤ, (⊤ : Subgroup (Multiplicative ℤ))])).indicator 1 ∉
      RestrictedProduct.heckeAlgebra (fun _ : Unit => Multiplicative ℤ) (fun _ => ⊤) ℂ := by
  rintro ⟨-, hl, -⟩
  let k : Πʳ _ : Unit, [Multiplicative ℤ, (⊤ : Subgroup (Multiplicative ℤ))] :=
    ⟨fun _ => Multiplicative.ofAdd 1, Filter.Eventually.of_forall fun _ => Subgroup.mem_top _⟩
  have hk1 : k ≠ 1 := fun h => absurd (congrArg (fun x => x ()) h) (by decide)
  have := hl k (fun _ => Subgroup.mem_top _) 1
  rw [mul_one, Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hk1),
    Set.indicator_of_mem (Set.mem_singleton 1)] at this
  exact zero_ne_one this

/-- The Satake parameter `c(h) = Σₙ h(n) 2ⁿ` of the character `n ↦ 2ⁿ` of `ℤ` at level `K = 1`
(counting measure): a non-trivial action with `V^K = ℂ`. -/
def twoPowSatakeParameter :
    Representation.SatakeParameter twoPow Measure.count (⊥ : Subgroup (Multiplicative ℤ)) where
  toFun h := ∫ g, (h : Multiplicative ℤ → ℂ) g * 2 ^ g.toAdd ∂Measure.count
  invariants_ne_bot := (Submodule.ne_bot_iff _).2 ⟨1, fun k => by
    show twoPow (k : Multiplicative ℤ) 1 = 1
    rw [Subgroup.mem_bot.1 k.2, MonoidHom.map_one twoPow, Module.End.one_apply], one_ne_zero⟩
  integral_smul h v _ := by
    rw [← integral_smul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show (h : Multiplicative ℤ → ℂ) g • ((2 : ℂ) ^ g.toAdd • v) = _
    rw [smul_smul]

/-- `c(twoPow, 1_{1}) = 2¹`: the parameter evaluates `h` against `n ↦ 2ⁿ`, not against `1`
(the trivial representation's `∫ h`) or `n ↦ 2⁻ⁿ` (`π(g⁻¹)`). -/
theorem twoPowSatakeParameter_indicator :
    twoPowSatakeParameter.toFun ⟨({Multiplicative.ofAdd 1} : Set (Multiplicative ℤ)).indicator 1,
      ⟨⟨HasCompactSupport.intro isCompact_singleton fun x hx => Set.indicator_of_notMem hx _, ⊥,
        isOpen_discrete _, fun g k hk => by rw [Subgroup.mem_bot.1 hk, mul_one]⟩,
        fun k hk g => by rw [Subgroup.mem_bot.1 hk, one_mul],
        fun k hk g => by rw [Subgroup.mem_bot.1 hk, mul_one]⟩⟩ = 2 := by
  show ∫ g, ({Multiplicative.ofAdd 1} : Set (Multiplicative ℤ)).indicator 1 g * 2 ^ g.toAdd
    ∂Measure.count = 2
  have e : (fun g : Multiplicative ℤ =>
      ({Multiplicative.ofAdd 1} : Set (Multiplicative ℤ)).indicator 1 g * (2 : ℂ) ^ g.toAdd) =
      ({Multiplicative.ofAdd 1} : Set (Multiplicative ℤ)).indicator fun g => (2 : ℂ) ^ g.toAdd :=
    funext fun g => by
      by_cases hg : g ∈ ({Multiplicative.ofAdd 1} : Set (Multiplicative ℤ))
      · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]
  rw [e, integral_indicator (measurableSet_singleton _), integral_singleton]
  simp only [Measure.real, MeasurableSpace.measurableSet_top, Measure.count_singleton',
    ENNReal.toReal_one, toAdd_ofAdd, zpow_ofNat, pow_one, one_smul]

/-- The Satake parameter of the trivial representation of `ℤˣ` (level `ℤˣ`) exists. -/
theorem satakeParameter_nonempty :
    Nonempty (Representation.SatakeParameter (Representation.trivial ℂ ℤˣ ℂ) Measure.count ⊤) :=
  ⟨trivialSatakeParameter _ _⟩

/-- `c(1, h) = ∫ h dμ` for the trivial representation. -/
theorem SatakeParameter.toFun_trivial {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {μ : Measure G} {K : Subgroup G}
    (c : Representation.SatakeParameter (Representation.trivial ℂ G ℂ) μ K)
    (h : K.sphericalHeckeAlgebra ℂ) : c.toFun h = ∫ g, (h : G → ℂ) g ∂μ := by
  have := c.integral_smul h 1 fun _ => rfl
  simp only [Representation.trivial_apply, smul_eq_mul, mul_one] at this
  exact this.symm

/-- Every Satake parameter of `n ↦ 2ⁿ` (level `1`, counting measure) is `h ↦ Σ h(n) 2ⁿ`, read off
the defining law at `v = 1`: catches the law with `π(g⁻¹)`, which forces `Σ h(n) 2⁻ⁿ`. -/
theorem SatakeParameter.toFun_twoPow
    (c : Representation.SatakeParameter twoPow Measure.count (⊥ : Subgroup (Multiplicative ℤ)))
    (h : (⊥ : Subgroup (Multiplicative ℤ)).sphericalHeckeAlgebra ℂ) :
    c.toFun h = ∫ g, (h : Multiplicative ℤ → ℂ) g * 2 ^ g.toAdd ∂Measure.count := by
  have := c.integral_smul h 1 fun k => by
    show twoPow (k : Multiplicative ℤ) 1 = 1
    rw [Subgroup.mem_bot.1 k.2, MonoidHom.map_one twoPow, Module.End.one_apply]
  have e : ∀ g : Multiplicative ℤ, twoPow g 1 = (2 : ℂ) ^ g.toAdd := fun g => by
    show (2 : ℂ) ^ g.toAdd • (1 : ℂ) = _
    rw [smul_eq_mul, mul_one]
  simp only [e, smul_eq_mul, mul_one] at this
  exact this.symm

/-- The Satake parameter of `π` is unique: `c(π)` is determined by `π`. -/
theorem satakeParameter_subsingleton {G V : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (π : Representation ℂ G V) (μ : Measure G) (K : Subgroup G) :
    Subsingleton (Representation.SatakeParameter π μ K) := by
  refine ⟨fun c c' => ?_⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot c.invariants_ne_bot
  have e : c.toFun = c'.toFun := funext fun h =>
    smul_left_injective ℂ hv0 ((c.integral_smul h v hv).symm.trans (c'.integral_smul h v hv))
  cases c; cases c'; cases e; rfl

/-- A unitary irreducible `π` embedded isometrically and equivariantly in
`L²(G)` (a discrete series representation) is tempered. -/
theorem isTempered_of_isometry {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (μ : Measure G) [μ.IsMulRightInvariant] (π : Representation ℂ G V)
    (hu : ∀ g v, ‖π g v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun g => π g v) (hirr : π.IsIrreducibleClosedSubspace ⊤)
    (T : V →ₗᵢ[ℂ] Lp ℂ 2 μ) (hT : ∀ g v, T (π g v) =
      Lp.compMeasurePreserving (· * g) (measurePreserving_mul_right μ g) (T v)) :
    π.IsTempered μ :=
  ⟨hu, hc, hirr, fun v _ _ ε hε => ⟨1, fun _ => T v, fun g _ => by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← hT,
      LinearIsometry.inner_map_map, sub_self, norm_zero, hε]⟩⟩

/-- The non-unitary character `n ↦ 2ⁿ` of `ℤ` is not tempered. -/
theorem not_isTempered_twoPow (μ : Measure (Multiplicative ℤ)) [μ.IsMulRightInvariant] :
    ¬ twoPow.IsTempered μ := fun h => by
  have := h.1 (Multiplicative.ofAdd 1) 1
  norm_num [twoPow] at this

/-- On `X = ℤ`, `λ = s · id`: `q^{-λ}(1) = q^{-s}`. -/
theorem qPowNegHom_int (q : ℕ) (hq : q ≠ 0) (s : ℂ) :
    LanglandsDual.qPowNegHom ℤ q (Multiplicative.ofAdd ((AddMonoidHom.mulRight s).comp
      (Int.castAddHom ℂ))) (Multiplicative.ofAdd 1) = (q : ℂ) ^ (-s) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hq), ← Complex.natCast_log]
  simp only [LanglandsDual.qPowNegHom, LanglandsDual.qPowNeg, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom, Int.cast_one,
    AddMonoidHom.coe_mulRight, one_mul]
  ring_nf

/-- `q^{-λ}` is trivial on `Λ_v = (2πi / log q) Hom(X, ℤ)`. -/
theorem qPowNegHom_lattice {Xd : Type*} [AddCommGroup Xd] (q : ℕ) (hq : 2 ≤ q) (m : Xd →+ ℤ) :
    LanglandsDual.qPowNegHom Xd q (Multiplicative.ofAdd
      ((2 * Real.pi * Complex.I / (Real.log q : ℂ)) • (Int.castAddHom ℂ).comp m)) = 1 := by
  have hl : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (Real.log_pos (by exact_mod_cast (by omega : 1 < q))).ne'
  refine MonoidHom.ext fun μ => ?_
  simp only [LanglandsDual.qPowNegHom, LanglandsDual.qPowNeg, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, AddMonoidHom.smul_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    Int.coe_castAddHom, smul_eq_mul, MonoidHom.one_apply]
  rw [show -(2 * Real.pi * Complex.I / (Real.log q : ℂ) * (m μ.toAdd : ℂ)) * (Real.log q : ℂ) =
      ((-m μ.toAdd : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
    rw [Int.cast_neg, div_mul_eq_mul_div, neg_mul, div_mul_cancel₀ _ hl]; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- Agreement with `Quotient.lift` of `t ↦ det(1 - q^{-s} r(t))⁻¹`. -/
theorem unramifiedLFactor_eq_lift {L : Type*} [Group L] {N : ℕ} (r : L →* GL (Fin N) ℂ) (q : ℕ)
    (s : ℂ) : ∃ hw, ConjClasses.unramifiedLFactor r q s = Quotient.lift
      (fun t => (Matrix.det (1 - (q : ℂ) ^ (-s) • (r t : Matrix (Fin N) (Fin N) ℂ)))⁻¹) hw :=
  ⟨_, rfl⟩

/-- For a character `r : L → GL₁(ℂ)` the local factor is `(1 - r(t) q^{-s})⁻¹`. -/
theorem unramifiedLFactor_glOne {L : Type*} [Group L] (r : L →* GL (Fin 1) ℂ) (q : ℕ) (s : ℂ)
    (t : L) : ConjClasses.unramifiedLFactor r q s (ConjClasses.mk t) =
      (1 - (q : ℂ) ^ (-s) * (r t : Matrix (Fin 1) (Fin 1) ℂ) 0 0)⁻¹ := by
  show (Matrix.det _)⁻¹ = _
  rw [Matrix.det_fin_one]
  simp only [Fin.isValue, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]

/-- The basic example: for `G = GL₁` over `ℚ`, `π = 1`, `r = 1`, `S = ∅`,
`L^S(s, π, r) = ζ(s)` for `Re s > 1`. -/
theorem partialLFunction_eq_riemannZeta (s : ℂ) (hs : 1 < s.re) :
    ConjClasses.partialLFunction (1 : Unit →* GL (Fin 1) ℂ) (∅ : Finset Nat.Primes)
      (fun _ => ConjClasses.mk 1) (fun p => (p : ℕ)) s = riemannZeta s := by
  rw [← riemannZeta_eulerProduct_tprod hs, ConjClasses.partialLFunction,
    ← (Equiv.subtypeUnivEquiv fun p : Nat.Primes => Finset.notMem_empty p).tprod_eq]
  refine tprod_congr fun p => ?_
  have h1 : ((1 : Unit →* GL (Fin 1) ℂ) (1 : Unit) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 := by
    simp only [PUnit.one_eq, MonoidHom.one_apply, Fin.isValue, Units.val_one, Matrix.one_apply_eq]
  rw [unramifiedLFactor_glOne, h1, mul_one]
  rfl

/-- With every place in `S`, `L^S = 1` (the empty Euler product). -/
theorem partialLFunction_univ {L P : Type*} [Group L] [Fintype P] {N : ℕ}
    (r : L →* GL (Fin N) ℂ) (c : P → ConjClasses L) (q : P → ℕ) (s : ℂ) :
    ConjClasses.partialLFunction r Finset.univ c q s = 1 := by
  have : IsEmpty {v : P // v ∉ Finset.univ} := ⟨fun v => v.2 (Finset.mem_univ _)⟩
  exact tprod_empty

/-- In `^L G_v = Ĝ ⋊ Γ_{F'_v/F_v}`, `Frob_v = 1 ∈ ℤ/n` acts by `θ`. -/
theorem frobeniusAction_ofAdd_one {M : Type*} [Group M] (n : ℕ) (θ : M) (hθ : θ ^ n = 1) :
    LanglandsDual.frobeniusAction n θ hθ (Multiplicative.ofAdd 1) = θ := by
  have h1 : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := Int.cast_one.symm
  simp only [LanglandsDual.frobeniusAction, AddMonoidHom.toMultiplicativeLeft_apply_apply,
    toAdd_ofAdd]
  rw [h1, ZMod.lift_coe]
  simp only [MonoidHom.toAdditiveRight_apply_apply, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat,
    pow_one, toMul_ofMul]

/-- The trivial representation is unramified for every `K`. -/
theorem isUnramifiedFor_trivial {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) :
    (Representation.trivial ℂ G ℂ).IsUnramifiedFor K :=
  ⟨isIrreducible_complex _, fun _ => ⟨⊤, isOpen_univ, fun _ _ => rfl⟩, invariants_trivial_ne_bot K⟩

end SatakeSanity
