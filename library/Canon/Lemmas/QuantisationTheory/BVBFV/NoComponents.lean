/-
States of theories without field components.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheory.BVBFV.StateRing
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph

/-!
# No field components

Without components there are no variables: a functional is its value on the empty list.  A
normalised state has the value one there, the contraction along a seam is the product, and the
fibre integral keeps the value with the factor one.

## Main results

* `QuantisationTheory.BVBFV.apply_nil_of_isCompositeSeamPairing`: the pairing is the product.
* `QuantisationTheory.BVBFV.eq_one_of_isFibreIntegral`: the fibre integral.
* `QuantisationTheory.BVBFV.apply_nil_of_isNormalisedFeynmanState`
* `QuantisationTheory.BVBFV.eq_of_isGluedFeynmanState_of_isEmpty`: the glued state is the state.
-/

open scoped Manifold ContDiff
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {ι : Type} [IsEmpty ι]

/-- Without components there are no variables. -/
theorem isEmpty_point {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {ρ : Type} {s : Set N} {deg : ρ → ℕ} :
    IsEmpty (compositeSpace n N ι ρ s deg).Point :=
  ⟨fun x => match x with
    | ⟨Sum.inl (_, i, _), _⟩ => isEmptyElim i
    | ⟨Sum.inr (_, I, _), _⟩ => isEmptyElim (I.1.head I.2)⟩

/-- Two forms on no points: the product of their values. -/
theorem wedgeValue_pair_of_dim_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p q N : ℕ}
    (hN : N = 0) (a : V [⋀^Fin p]→L[ℝ] ℝ) (b : V [⋀^Fin q]→L[ℝ] ℝ) (w : Fin N → V) :
    wedgeValue [(⟨p, a⟩ : HomForm V), ⟨q, b⟩] w =
      wedgeValue [(⟨p, a⟩ : HomForm V)] w * wedgeValue [(⟨q, b⟩ : HomForm V)] w := by
  subst hN
  by_cases h : p = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [wedgeValue_cons _ _ (d := 0) (N := 0) rfl rfl]
    simp [wedgeValue_singleton_apply]
  · have h₁ : wedgeValue [(⟨p, a⟩ : HomForm V), ⟨q, b⟩] w = 0 :=
      dif_neg (by simp [degreeSum]; omega)
    rcases not_and_or.1 h with hp | hq
    · rw [h₁, show wedgeValue [(⟨p, a⟩ : HomForm V)] w = 0 from
        dif_neg (by simpa [degreeSum] using hp), zero_mul]
    · rw [h₁, show wedgeValue [(⟨q, b⟩ : HomForm V)] w = 0 from
        dif_neg (by simpa [degreeSum] using hq), mul_zero]

section Pairing

variable {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {gf₁ : GaugeFixing P₁}
  {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {c : ResidualBases gf}

/-- The product of two kernels on no points has the product of their values. -/
theorem kernelProduct_nil (κ κ' : SeamKernel G 0)
    (fs : (Fin 0 → G.S) → List (HomForm (PowerVector n 0))) (hfs : ∀ y, fs y = []) {x y w} :
    kernelProduct G κ κ' x y w = kernelIntegrand G fs κ x y w * kernelIntegrand G fs κ' x y w := by
  simp only [kernelProduct, kernelIntegrand, hfs, List.nil_append, List.singleton_append]
  rw [wedgeValue_pair_of_dim_zero (by simp), wedgeValue_pair_of_dim_zero (by simp),
    wedgeValue_pair_of_dim_zero (by simp), wedgeValue_pair_of_dim_zero (by simp)]
  push_cast
  ring

variable [Fintype ι]

/-- **The pairing along a seam of functionals without components is the product.** -/
theorem apply_nil_of_isCompositeSeamPairing
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (h : IsCompositeSeamPairing G f₁ f₂ F) : F [] = f₁ [] * f₂ [] := by
  obtain ⟨-, r₁, r₂, -, hw⟩ := h
  obtain ⟨w, hc, -, hl⟩ := hw []
  rw [hl]
  have hw0 : IsCompositeSeamContraction G f₁ f₂ [] [] (w [] []) := by
    simpa using hc ([], [], 1) (by simp [splits]) (by simp)
  simp only [splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  refine PowerSeries.ext fun K => AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  obtain ⟨m, κ₁, κ₂, -, hκ, -, he⟩ := hw0 K
  rw [he e, EmptyStateModel.coeff_coeff_mul,
    Finset.sum_eq_single 0 (fun k _ hk => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact mul_eq_zero_of_right _ (Fintype.sum_empty _)) (by simp)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Fintype.sum_unique,
    Nat.cast_zero, sub_zero]
  refine Finset.sum_congr rfl fun K' hK' => finsum_congr fun e₁ => ?_
  have hK'' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hK')
  obtain ⟨⟨-, hA⟩, -⟩ := hκ 0 (Nat.zero_le _) default default K' hK'' e₁
  obtain ⟨-, ⟨-, hB⟩⟩ := hκ 0 (Nat.zero_le _) default default (K - K') (Nat.sub_le _ _) (e - e₁)
  have h₁ := (hA fun r => r.elim0).2
  have h₂ := (hB fun r => r.elim0).2
  simp only [List.ofFn_zero, List.nil_append] at h₁ h₂
  rw [configurationIntegral_empty] at h₁ h₂ ⊢
  simp only [signedKernelSum, Fintype.sum_unique]
  rw [kernelProduct_nil _ _ (fun _ => []) fun _ => rfl]
  simp [contractionSign, interleavingSign]
  convert (congrArg₂ (· * ·) h₁ h₂).symm using 6 <;> simp

/-- **A fibre integral without components keeps the value and has the factor one.** -/
theorem eq_one_of_isFibreIntegral {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ}
    {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    {Ψ₀ : List (compositeSpace n P.N ι ρ' P.aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart deg deg' M L F Ψ₀ κ) : κ = 1 ∧ Ψ₀ [] = F [] := by
  have : IsEmpty (Bool × ι × ρ) := ⟨fun x => isEmptyElim x.2.1⟩
  have : IsEmpty (Bool × ι × ρ') := ⟨fun x => isEmptyElim x.2.1⟩
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, hdual, -, -, -, -, -, -, -, hF, hexp, hκ⟩ := h
  obtain rfl : m = 0 := by
    by_contra hm
    have h1 := (hdual ⟨0, Nat.pos_of_ne_zero hm⟩ ⟨0, Nat.pos_of_ne_zero hm⟩).2
    rw [if_pos rfl, Subsingleton.elim (e _) 0, Subsingleton.elim (f _) 0] at h1
    simp [coordinatePairing] at h1
  refine ⟨?_, ?_⟩
  · rw [hκ]
    simp [gaussianFactor, frameBerezinian, gaussianNormalisation, Matrix.signature,
      Matrix.posInertia, Matrix.negInertia, Matrix.charpoly, Matrix.det_isEmpty,
      HahnSeries.single_zero_one]
  · have hg : F [] = g [] := by
      have := congrFun hF []
      rwa [comap_nil, mul_nil, exp_nil, one_mul] at this
    refine PowerSeries.ext fun K => ((hexp [] K).2).trans ?_
    rw [List.map_nil, finsum_eq_single _ 0 fun j hj => ?_]
    · simp [hbarMonomial, hg]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [Function.iterate_succ_apply']
      simp [seriesContraction]

end Pairing

section States

variable [Fintype ι] {P : PolarisedManifold n} {gf gf' : GaugeFixing P}
  {c : ResidualBases gf} {c' : ResidualBases gf'}

/-- **A normalised state without components has the value one.** -/
theorem apply_nil_of_isNormalisedFeynmanState {V : Interaction n P.M ι} [IsEmpty V.Monomial]
    {Ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsNormalisedFeynmanState V c c' Ψ) : Ψ [] = 1 := by
  obtain ⟨e, z, ⟨k, b, t, -, -, hκ⟩, rfl⟩ := h
  rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, pow_zero] at hκ
  have hs : feynmanState V c'.gaugeData P.orientation P.boundaryOrientation [] = 1 := by
    refine PowerSeries.ext fun k => ?_
    rcases k with _ | k
    · rw [coeff_zero_feynmanState_empty, PowerSeries.coeff_one, if_pos rfl]
    · rw [feynmanState, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg k.succ_ne_zero,
        Fintype.sum_empty, smul_zero]
  rw [Pi.smul_apply, comap_nil, hs, smul_eq_mul, mul_one]
  refine (constantCoefficient_eq_one ?_)
  exact hκ
where
  constantCoefficient_eq_one {e : ℤ} {z : ℂ}
      (h : HahnSeries.single e z = HahnSeries.single (0 : ℤ) (1 : ℂ)) :
      constantCoefficient z e = 1 := by
    obtain rfl : e = 0 := by
      by_contra he
      simpa [HahnSeries.coeff_single_of_ne (Ne.symm he)] using
        congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h
    rw [HahnSeries.single_injective _ h]
    simp [constantCoefficient, hbarMonomial]

/-- **Without components the glued state is the normalised state.** -/
theorem eq_of_isGluedFeynmanState_of_isEmpty {P₁ P₂ : PolarisedManifold n}
    (G : BoundaryGluing P₁ P₂ P) {g₁ g₁' : GaugeFixing P₁} {g₂ g₂' : GaugeFixing P₂}
    {c₁ : ResidualBases g₁} {c₁' : ResidualBases g₁'} {c₂ : ResidualBases g₂}
    {c₂' : ResidualBases g₂'} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
    {V : Interaction n P.M ι} [IsEmpty V₁.Monomial] [IsEmpty V₂.Monomial] [IsEmpty V.Monomial]
    {Ψ₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {Ψ₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {Ψ Φ : List (c.gaugeData.variables ι).Point → StateRing}
    (h₁ : IsNormalisedFeynmanState V₁ c₁ c₁' Ψ₁) (h₂ : IsNormalisedFeynmanState V₂ c₂ c₂' Ψ₂)
    (h : IsNormalisedFeynmanState V c c' Ψ) (hΦ : IsGluedFeynmanState G c₁ c₂ c Ψ₁ Ψ₂ Φ) :
    Φ = Ψ := by
  have := isEmpty_point (n := n) (ι := ι) (N := P.N) (ρ := c.gaugeData.Res) (s := P.aPart)
    (deg := c.gaugeData.deg)
  funext l
  obtain rfl : l = [] := by
    rcases l with _ | ⟨x, _⟩
    · rfl
    · exact this.elim x
  obtain ⟨_, _, _, _, -, -, -, -, F, Ψ₀, e, z, hF, hfib, hΦ⟩ := hΦ
  subst hΦ
  obtain ⟨hκ, hΨ₀⟩ := eq_one_of_isFibreIntegral hfib
  show constantCoefficient z e * Ψ₀ [] = Ψ []
  rw [apply_nil_of_isNormalisedFeynmanState.constantCoefficient_eq_one
    (hκ.trans HahnSeries.single_zero_one.symm), one_mul]
  refine hΨ₀.trans ((apply_nil_of_isCompositeSeamPairing hF).trans ?_)
  rw [apply_nil_of_isNormalisedFeynmanState h₁, apply_nil_of_isNormalisedFeynmanState h₂,
    apply_nil_of_isNormalisedFeynmanState h, mul_one]

end States

end QuantisationTheory.BVBFV

end
