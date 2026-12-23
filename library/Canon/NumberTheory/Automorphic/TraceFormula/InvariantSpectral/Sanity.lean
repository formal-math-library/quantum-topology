import Canon.NumberTheory.Automorphic.TraceFormula.InvariantSpectral

noncomputable section

open MeasureTheory TraceFormula
open scoped InnerProductSpace

namespace TraceFormula.InvariantSpectralSanity

/-- `ℤ/2`, written multiplicatively. -/
abbrev G2 : Type := Multiplicative (ZMod 2)

/-- `ℤ`, written multiplicatively, a discrete group. -/
abbrev GZ : Type := Multiplicative ℤ

/-- The discrete σ-algebra on `ℤ`. -/
instance : MeasurableSpace GZ := ⊤

/-- On `𝔥 = ℝ` with `a = 0`, `Y_ν = Im ν(1)`. -/
theorem imPart_bot_real (ν : ℝ →L[ℝ] ℂ) :
    (AutomorphicRepresentation.infinitesimalCharacterParts (⊥ : Submodule ℝ ℝ) ν).2 = (ν 1).im := by
  have h2 : (InnerProductSpace.toDual ℝ ℝ).symm (Complex.imCLM.comp ν) = (ν 1).im := by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (x := 1)
      (y := Complex.imCLM.comp ν)
    rw [Real.inner_apply, mul_one] at h
    simpa using h
  unfold AutomorphicRepresentation.infinitesimalCharacterParts
  dsimp only
  rw [Submodule.starProjection_eq_self_iff.2
    (by rw [Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top), h2]

/-- In the abelian model, (M,S)-equivalence with `ss = id`, `C = 1` is equality. -/
theorem isMSEquivalent_model {γ γ' : G2}
    (h : IsMSEquivalent (MonoidHom.id G2) id (fun _ => ⊥) γ γ') : γ' = γ := by
  obtain ⟨δ, h1, -⟩ := h
  simp only [id] at h1
  rwa [mul_comm δ⁻¹ γ', mul_assoc, inv_mul_cancel, mul_one] at h1

/-- The equivalence relation it generates is equality. -/
theorem eq_of_eqvGen_model {γ γ' : G2}
    (h : Relation.EqvGen (IsMSEquivalent (MonoidHom.id G2) id (fun _ => ⊥)) γ γ') : γ = γ' := by
  induction h with
  | rel x y hxy => exact (isMSEquivalent_model hxy).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Hence every representative of the class of `γ` is `γ`. -/
theorem eq_of_quot_model {γ γ' : G2}
    (h : Quot.mk (IsMSEquivalent (MonoidHom.id G2) id (fun _ => ⊥)) γ =
      Quot.mk (IsMSEquivalent (MonoidHom.id G2) id (fun _ => ⊥)) γ') : γ = γ' :=
  eq_of_eqvGen_model (Quot.eqvGen_exact h)

/-- `ℤ ⧸ 0` is infinite. -/
instance : Infinite (GZ ⧸ (⊥ : Subgroup GZ)) :=
  (QuotientGroup.quotientBot.toEquiv.infinite_iff).2 inferInstance

/-- Representatives `ν_true = Re` (imaginary norm `0`), `ν_false = i·` (imaginary norm `1`). -/
def nuB : Bool → ℝ →L[ℝ] ℂ := fun b =>
  if b then Complex.ofRealCLM else Complex.I • Complex.ofRealCLM

/-- The classes of imaginary norm `1` are `{false}`. -/
theorem imaginaryNormLevel_nuB_one :
    AutomorphicRepresentation.imaginaryNormLevel (⊥ : Submodule ℝ ℝ) nuB 1 = {false} := by
  ext b; cases b <;> simp [AutomorphicRepresentation.imaginaryNormLevel, imPart_bot_real, nuB]

/-- The classes of imaginary norm `0` are `{true}`. -/
theorem imaginaryNormLevel_nuB_zero :
    AutomorphicRepresentation.imaginaryNormLevel (⊥ : Submodule ℝ ℝ) nuB 0 = {true} := by
  ext b; cases b <;> simp [AutomorphicRepresentation.imaginaryNormLevel, imPart_bot_real, nuB]

/-- `J_1(f) = J_{χ_false}(f)`: only the class with `‖Im ν_χ‖ = 1` contributes at `t = 1`. -/
theorem infinitesimalNormComponent_one (J : Bool → ℂ) :
    infinitesimalNormComponent (⊥ : Submodule ℝ ℝ) nuB J 1 = J false := by
  rw [infinitesimalNormComponent, imaginaryNormLevel_nuB_one, finsum_mem_singleton]

/-- `J_0(f) = J_{χ_true}(f)`: a class with real `ν_χ` sits at `t = 0`, whatever its real part. -/
theorem infinitesimalNormComponent_zero (J : Bool → ℂ) :
    infinitesimalNormComponent (⊥ : Submodule ℝ ℝ) nuB J 0 = J true := by
  rw [infinitesimalNormComponent, imaginaryNormLevel_nuB_zero, finsum_mem_singleton]

/-- `a^M` in the model, from `a^M(S,γ) = 5` for every class. -/
def aModel : msEquivalenceClasses (MonoidHom.id G2) id (fun _ => ⊥) → ℂ :=
  stabilizedCoefficient (MonoidHom.id G2) id (fun _ => ⊥) (MonoidHom.id G2) ⊥ fun _ => 5

/-- The class of `1` meets `K_M^S`: `a^M(1) = a^M(S,1) = 5`. -/
theorem stabilizedCoefficient_one :
    aModel (Quot.mk _ 1) = 5 := by
  unfold aModel stabilizedCoefficient
  rw [if_pos ⟨1, rfl, 1, by simp⟩]

/-- The class of the generator `g ≠ 1` does not meet `K_M^S = 1`: `a^M(g) = 0`. -/
theorem stabilizedCoefficient_generator :
    aModel (Quot.mk _ (Multiplicative.ofAdd 1)) = 0 := by
  unfold aModel stabilizedCoefficient
  rw [if_neg]
  rintro ⟨γ₀, h, m, hm⟩
  rw [eq_of_quot_model h, MonoidHom.id_apply, id, mul_comm m⁻¹, mul_assoc, inv_mul_cancel,
    mul_one, Subgroup.mem_bot] at hm
  exact absurd (congrArg Multiplicative.toAdd hm) (by decide)

/-- `Π_{t,unit}`: `true` at `t = 0`, `false` at `t > 0`. -/
def ptB : NNReal → Set Bool := fun t => {b | (b = true ↔ t = 0)}

/-- `I_{t,disc}(f) = 2f` at `t = 0`, `3f` at `t > 0`. -/
def idiscB : NNReal → ℂ → ℂ := fun t f => (if t = 0 then 2 else 3) * f

theorem ptB_of_eq {t : NNReal} (ht : t = 0) : ptB t = {true} := by
  ext b; cases b <;> simp [ptB, ht]

theorem ptB_of_ne {t : NNReal} (ht : t ≠ 0) : ptB t = {false} := by
  ext b; cases b <;> simp [ptB, ht]

/-- `a^G_disc(true) = 2`, `a^G_disc(false) = 3` are the discrete coefficients of `I_{t,disc}`. -/
theorem isDiscreteCoefficient_model :
    IsDiscreteCoefficient ptB (fun _ f => f) idiscB fun b => if b then 2 else 3 := by
  intro t f
  refine ⟨Set.toFinite _, ?_⟩
  by_cases ht : t = 0
  · rw [ptB_of_eq ht, finsum_mem_singleton]; simp [idiscB, ht]
  · rw [ptB_of_ne ht, finsum_mem_singleton]; simp [idiscB, ht]

/-- The constant coefficient `1` is not the discrete coefficient family: `I_{0,disc}(1) = 2`. -/
theorem not_isDiscreteCoefficient_one :
    ¬ IsDiscreteCoefficient ptB (fun _ f => f) idiscB fun _ => 1 := by
  intro h
  have h0 := (h 0 1).2
  rw [ptB_of_eq rfl, finsum_mem_singleton] at h0
  norm_num [idiscB] at h0

/-- An infinite family of nonzero terms is not a discrete expansion, even of `I = 0`. -/
theorem not_isDiscreteCoefficient_infinite :
    ¬ IsDiscreteCoefficient (fun _ => (Set.univ : Set ℕ)) (fun _ f => f) (fun _ _ => 0)
      fun _ => 1 := by
  intro h
  have h0 := (h 0 1).1
  simp only [Set.univ_inter, one_mul, Function.support_const one_ne_zero] at h0
  exact Set.infinite_univ h0

/-- The model `Π_{t,disc}` with `a^M_disc = [σ = true]`, `σ_λ = σ`, constituents `{σ_λ}`. -/
def discModel (reg : Set (Equiv.Perm Bool)) : Set Bool :=
  discreteSpectrumSupport (Lv := Unit) (P := fun _ => Bool) (Λ := fun _ => Unit)
    (T := fun _ => Bool) (W := fun _ => Equiv.Perm Bool) (fun _ _ => Set.univ)
    (fun _ σ => if σ then 1 else 0) (fun _ σ _ => σ) (fun _ => reg) (fun _ τ => {τ}) 0

/-- With `W_reg = {1}`, `Π_{0,disc} = {true}`: `false` has `a^M_disc = 0`. -/
theorem discModel_one : discModel {1} = {true} := by
  ext π; cases π <;> simp [discModel, discreteSpectrumSupport]

/-- With `W_reg = {swap}`, which fixes no `σ_λ`, `Π_{0,disc} = ∅`. -/
theorem discModel_swap : discModel {Equiv.swap true false} = ∅ := by
  ext π
  cases π <;> simp [discModel, discreteSpectrumSupport, Equiv.Perm.smul_def]

/-- `π^G` for `π ∈ Π_temp(M)`: the one representation `M` itself (`Levis = Bool`, `G = true`). -/
def indB : ∀ _ : Bool, Unit → Bool := fun M _ => M

/-- `Θ_r(f) = f(r)`. -/
def thetaB : Bool → (Bool → ℂ) → ℂ := fun r f => f r

/-- The indicator `[· = true]` on `G(F_w) = Bool`. -/
def indT : Bool → ℂ := fun b => if b then 1 else 0

/-- `f_w = [· = true]` is cuspidal: its character vanishes on the induced from `M = false`,
though not on `G = true`. -/
theorem isCuspidalLocal_indicator :
    IsCuspidalLocal true indB thetaB indT := by
  intro M hM
  cases M
  · ext u; simp [characterDescent, indB, thetaB, indT]
  · exact absurd rfl hM

/-- `f_w = 1` is not cuspidal. -/
theorem not_isCuspidalLocal_one : ¬ IsCuspidalLocal true indB thetaB fun _ => 1 := by
  intro h
  have := congrFun (h false (by decide)) ()
  simp [characterDescent, thetaB] at this

/-- `G(𝔸)¹ = G(F_w) = Bool`, `G(𝔸^w) = Unit`. -/
def pB : Bool → Bool × Unit := fun x => (x, ())

/-- `[· = true] ⊗ 1` is cuspidal at `w`. -/
theorem isCuspidalAt_indicator :
    IsCuspidalAt true indB thetaB ⊤ ⊤ pB indT :=
  ⟨1, fun _ => ⟨indT, Submodule.mem_top⟩, fun _ => ⟨1, Submodule.mem_top⟩,
    fun _ => isCuspidalLocal_indicator, fun x => by simp [pB]⟩

/-- `1` is not cuspidal at `w`: every cuspidal `f_{w,i}` vanishes at `false`, so any sum does. -/
theorem not_isCuspidalAt_one : ¬ IsCuspidalAt true indB thetaB ⊤ ⊤ pB fun _ => 1 := by
  rintro ⟨n, fw, fo, hc, hf⟩
  have hz : ∀ i, (fw i : Bool → ℂ) false = 0 := fun i => by
    simpa [characterDescent, indB, thetaB] using congrFun (hc i false (by decide)) ()
  simpa [pB, hz] using hf false

/-- For a Levi `M ≠ G`, a linear form `T` on
`H(G(𝔸)¹)` with `T(f_w ⊗ f^w) = Φ(f_{w,M}) Ψ(f^w)` on `H(G(F_w)) × H(G(𝔸^w))` (`Φ` linear on
functions on `Π_temp(M(F_w))`, `f_{w,M} = characterDescent (ind M) f_{w,G}`) vanishes on every `f`
cuspidal at `w`. -/
theorem isCuspidalAt_map_eq_zero_of_descent {ℒ PG Gw Go GA : Type*} {PL : ℒ → Type*} (G₀ : ℒ)
    (ind : ∀ M, PL M → PG) (Θ : PG → (Gw → ℂ) → ℂ) (Hw : Submodule ℂ (Gw → ℂ))
    (Ho : Submodule ℂ (Go → ℂ)) (p : GA → Gw × Go) (M : ℒ) (hM : M ≠ G₀)
    (Φ : (PL M → ℂ) →ₗ[ℂ] ℂ) (Ψ : (Go → ℂ) → ℂ) (T : (GA → ℂ) →ₗ[ℂ] ℂ)
    (hT : ∀ fw ∈ Hw, ∀ fo ∈ Ho, T (fun x => fw (p x).1 * fo (p x).2) =
      Φ (characterDescent (ind M) fun r => Θ r fw) * Ψ fo)
    (f : GA → ℂ) (hf : IsCuspidalAt G₀ ind Θ Hw Ho p f) : T f = 0 := by
  obtain ⟨n, fw, fo, hc, hfx⟩ := hf
  have hfe : f = ∑ i, fun x => (fw i : Gw → ℂ) (p x).1 * (fo i : Go → ℂ) (p x).2 := by
    funext x; rw [hfx x, Finset.sum_apply]
  rw [hfe, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hT _ (fw i).2 _ (fo i).2, hc i M hM, map_zero, zero_mul]

/-- The trivial representation of `ℤ` is square integrable modulo `Z = ℤ`. -/
theorem isDiscreteSeries_trivial_top :
    Representation.IsDiscreteSeries (1 : GZ →* (ℂ →L[ℂ] ℂ)) ⊤ (Measure.dirac 1) :=
  ⟨fun g u v => by simp, fun v => by simpa using continuous_const, inferInstance,
    fun W _ _ => Ideal.eq_bot_or_top W,
    fun u v => ⟨fun _ => ‖⟪u, v⟫_ℂ‖, fun g => by simp, memLp_const _⟩⟩

/-- It is not square integrable modulo `Z = 1` (`ℤ` with counting measure). -/
theorem not_isDiscreteSeries_trivial_bot :
    ¬ Representation.IsDiscreteSeries (1 : GZ →* (ℂ →L[ℂ] ℂ)) ⊥ Measure.count := by
  rintro ⟨-, -, -, -, h⟩
  obtain ⟨φ, hφ, hL⟩ := h 1 1
  have hφ1 : φ = fun _ => 1 := by
    funext q
    refine QuotientGroup.induction_on q fun g => ?_
    simpa [RCLike.inner_apply] using hφ g
  rw [hφ1, memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top,
    Measure.count_apply_infinite Set.infinite_univ] at hL
  simp at hL

/-- The trivial representation on `ℂ²` is reducible, so not in the discrete series. -/
theorem not_isDiscreteSeries_reducible :
    ¬ Representation.IsDiscreteSeries
      (1 : GZ →* (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ⊤
      (Measure.dirac 1) := by
  rintro ⟨-, -, -, hirr, -⟩
  rcases hirr (ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    (Submodule.closed_of_finiteDimensional _)
    (fun g v hv => by simpa using hv) with h | h
  · have h0 :=
      Submodule.mem_span_singleton_self (R := ℂ) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    rw [h, Submodule.mem_bot] at h0
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) h0
    simp at this
  · have h1 : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈
        ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
      rw [h]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) ha
    simp at this

end TraceFormula.InvariantSpectralSanity

