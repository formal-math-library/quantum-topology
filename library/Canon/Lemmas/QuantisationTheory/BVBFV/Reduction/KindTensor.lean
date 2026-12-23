/-
Pushforwards along a Lagrangian subspace that is a sum of parts in `A` and in `B`.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.CoordinateKinds
import Canon.FieldTheoryResults.BVBFV.GluedSeries

/-!
# Contractions of the two kinds of residual coordinates

The Lagrangian subspaces of a chain contraction are sums of a part in the coordinates of `A` and one
in those of `B`.  The free action pairs coordinates of different kinds, and so does the contraction
along such a subspace.  Hence the Gaussian average of the state is, at each order, one finite sum of
contractions for all lists with boundedly many letters of one representation, and it vanishes on
many letters of one representation.

## Main results

* `QuantisationTheory.BVBFV.contractionTensor_eq_zero_of_kind`
* `QuantisationTheory.BVBFV.eventuallyAgree_contractionExp_of_expectation`
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {m : ℕ} {de : Fin m → ℤ}
  {e : Fin m → Bool × ι × W.Res → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}
  {K : Bool → Submodule ℝ (W.Res → ℝ)}

/-- The projection to the coordinates of one kind. -/
def kindMatrix (W : ResidualSpace P) (ι : Type) (t : Bool) :
    Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ :=
  Matrix.diagonal fun y => if y.1 = t then 1 else 0

/-- The free action pairs the two kinds. -/
theorem kindMatrix_mul_actionMatrix (t : Bool) :
    kindMatrix W ι t * actionMatrix W ι = actionMatrix W ι * kindMatrix W ι !t := by
  ext ⟨b, y⟩ ⟨b', z⟩
  rw [kindMatrix, kindMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
  cases b <;> cases b' <;> cases t <;>
    simp [actionMatrix, ResidualSpace.actionCoefficient]

/-- **A contraction along a sum of parts of the two kinds pairs the two kinds.** -/
theorem contractionTensor_eq_zero_of_kind
    (hL : Submodule.span ℝ (Set.range e) = componentSubspace ι K) (hdet : q.det ≠ 0)
    (hact : ∀ r s, actionValue W (e r) (e s) = q r s) (y z : Bool × ι × W.Res) (h : y.1 = z.1) :
    contractionTensor e q y z = 0 := by
  set E := Matrix.of e
  set A := actionMatrix W ι
  have hB : ∀ t, ∃ B : Matrix (Fin m) (Fin m) ℝ, E * kindMatrix W ι t = B * E := by
    intro t
    have hr : ∀ r, (fun y => e r y * if y.1 = t then 1 else 0) ∈
        Submodule.span ℝ (Set.range e) := by
      intro r
      have hmem : e r ∈ componentSubspace ι K := hL ▸ Submodule.subset_span ⟨r, rfl⟩
      rw [hL]
      simp only [componentSubspace, Submodule.mem_iInf, Submodule.mem_comap] at hmem ⊢
      intro b i
      by_cases hb : b = t
      · convert hmem b i using 1
        ext s
        simp [LinearMap.funLeft_apply, hb]
      · convert (K b).zero_mem using 1
        ext s
        simp [LinearMap.funLeft_apply, hb]
    choose B hB using fun r => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hr r)
    refine ⟨Matrix.of B, ?_⟩
    ext r y
    rw [kindMatrix, Matrix.mul_diagonal, Matrix.mul_apply]
    refine (congrFun (hB r) y).symm.trans ?_
    simp [E]
  choose B hB using hB
  have hq : E * A * Eᵀ = q := by
    rw [of_mul_actionMatrix_mul_transpose]
    exact Matrix.ext hact
  have hqi : q⁻¹ * q = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit hdet)
  have hqi' : q * q⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)
  have hD : ∀ t, (kindMatrix W ι t)ᵀ = kindMatrix W ι t := fun t => Matrix.diagonal_transpose _
  have hBq : ∀ t, B t * q = q * (B !t)ᵀ := fun t => by
    calc B t * q = E * kindMatrix W ι t * A * Eᵀ := by
          rw [hB, ← hq]
          simp only [Matrix.mul_assoc]
      _ = E * A * (E * kindMatrix W ι !t)ᵀ := by
          rw [Matrix.transpose_mul, hD, Matrix.mul_assoc E, kindMatrix_mul_actionMatrix]
          simp only [A, Matrix.mul_assoc]
      _ = _ := by
          rw [hB, Matrix.transpose_mul, ← hq]
          simp only [Matrix.mul_assoc]
  have hqB : ∀ t, q⁻¹ * B t = (B !t)ᵀ * q⁻¹ := fun t => by
    calc q⁻¹ * B t = q⁻¹ * (B t * q) * q⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc (B t), hqi', Matrix.mul_one]
      _ = _ := by rw [hBq, ← Matrix.mul_assoc, hqi, Matrix.one_mul]
  have hzero : ∀ t, kindMatrix W ι t * contractionTensor e q * kindMatrix W ι t = 0 := fun t => by
    calc kindMatrix W ι t * contractionTensor e q * kindMatrix W ι t =
          (E * kindMatrix W ι t)ᵀ * q⁻¹ * (E * kindMatrix W ι t) := by
          rw [Matrix.transpose_mul, hD, contractionTensor]
          simp only [E, Matrix.mul_assoc]
      _ = Eᵀ * (B t)ᵀ * (q⁻¹ * B t) * E := by
          rw [hB, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = (E * kindMatrix W ι (!t) * kindMatrix W ι t)ᵀ * q⁻¹ * E := by
          rw [hqB, hB, Matrix.mul_assoc (B !t), hB, ← Matrix.mul_assoc, Matrix.transpose_mul,
            Matrix.transpose_mul]
      _ = 0 := by
          rw [Matrix.mul_assoc E, show kindMatrix W ι (!t) * kindMatrix W ι t = 0 by
            rw [kindMatrix, kindMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
            exact congrArg Matrix.diagonal (funext fun y => by cases y.1 <;> cases t <;> simp)]
          simp
  have hyz := congrFun (congrFun (hzero y.1) y) z
  rw [kindMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at hyz
  simpa [h] using hyz

/-- A functional that is the limit of a stable sequence on each list is its uniform limit. -/
theorem eventuallyAgree_of_forall_eventually {G : GradedSpace.{0}} {w : G.Point → ℕ}
    {a : ℕ → List G.Point → StateRing} {b : List G.Point → StateRing}
    (ha : EventuallyAgree w (fun N => a (N + 1)) a)
    (hb : ∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (b l) = PowerSeries.coeff K (a N l)) :
    EventuallyAgree w (fun _ => b) a := by
  obtain ⟨b', hb', -⟩ := exists_stable_limit a ha
  obtain rfl : b' = b := funext fun l => PowerSeries.ext fun K => by
    obtain ⟨N, h₁, h₂⟩ := ((hb'.apply l K).and (hb l K)).exists
    exact h₁.trans h₂.symm
  exact hb'

variable [hd : DecidableEq ι] {A : ℕ} {X : List (W.gaugeData.variables ι).Point → StateRing}
  {g : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point → StateRing}
  {Ψ₀ : List (W'.gaugeData.variables ι).Point → StateRing}

/-- **The Gaussian average of a state along a sum of parts of the two kinds** is at each order one
finite sum of contractions for all lists with boundedly many letters of one representation, and it
vanishes on many letters of one representation. -/
theorem eventuallyAgree_contractionExp_of_expectation (hM : IsResidualReduction W W' M)
    (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    (horth : ∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0)
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (hact : ∀ r s, actionValue W (e r) (e s) = q r s)
    (hdet : q.det ≠ 0) (hL : Submodule.span ℝ (Set.range e) = componentSubspace ι K)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (hA : HasKindBound A 0 X)
    (hFg : comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
      (mul (exp W.residualAction) X) = mul (exp (seriesQuadratic de q _)) g)
    (hΨ : IsSeriesExpectation de q _ g Ψ₀) :
    (∀ b, EventuallyAgree (sideWeight b) (fun _ => Ψ₀) fun N => mul (exp W'.residualAction)
      (comap (substitutionMap (componentMatrix ι M))
        (contractionExp (contractionTensor e q) N X))) ∧ HasLetterBound (2 * A) Ψ₀ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hc := contractionTensor_eq_zero_of_kind hL hdet hact
  have hev := eventually_coeff_eq_contractionExp hM he horth hq hact hX hFg hΨ
  refine ⟨fun b => eventuallyAgree_of_forall_eventually
    (((eventuallyAgree_contractionExp hA hc b).comap _ fun x y hy =>
      ((kind_of_mem_apply_substitutionMap _ x y hy).1 b).le).mul _) hev, fun k l hne t => ?_⟩
  obtain ⟨N, hN⟩ := (hev l k).exists
  rw [hN] at hne
  exact ((hasLetterBound_contractionExp hA hc N).comap _).mul
    (isResidualOnly_exp_residualAction W') k l hne t

/-- **The fibre integral of the Feynman series over a sum of parts of the two kinds** is at each
order one finite sum of contractions of the two kinds, for all lists with boundedly many letters of
one representation, and it vanishes on many letters of one representation. -/
theorem exists_contraction_of_isFibreIntegral {V : Interaction n P.M ι}
    (hM : IsResidualReduction W W' M) {κ : LaurentSeries ℂ}
    (h : IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) (componentSubspace ι K)
      (W.state V) Ψ₀ κ) :
    (∃ c, IsHomotopyTensor W W' M c ∧ (∀ y z, y.1 = z.1 → c y z = 0) ∧
      ∀ b, EventuallyAgree (sideWeight b) (fun _ => Ψ₀) fun N => mul (exp W'.residualAction)
        (comap (substitutionMap (componentMatrix ι M)) (contractionExp c N
          (feynmanState V W.gaugeData P.orientation P.boundaryOrientation)))) ∧
      HasLetterBound (2 * maxArity V) Ψ₀ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨m, de, e, f, σ, q, g, hL, hdeg, horth, hdual, -, -, -, hqq, hdet, -, hg₂, hFg, hΨ, -⟩ := h
  have he := fun r y => (hdeg r y).1
  have hq := fun r s => (hqq r s).2
  have hact := fun r s => actionValue_eq_exponent he hq hg₂ hFg r s
  obtain ⟨h₁, h₂⟩ := eventuallyAgree_contractionExp_of_expectation hM he (fun r x => (horth r x).1)
    hq hact hdet hL (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V))
    (hasKindBound_feynmanState V W) hFg hΨ
  exact ⟨⟨_, isHomotopyTensor_contractionTensor hM σ hdeg horth hdual hdet hq hact,
    contractionTensor_eq_zero_of_kind hL hdet hact, h₁⟩, h₂⟩

end QuantisationTheory.BVBFV
