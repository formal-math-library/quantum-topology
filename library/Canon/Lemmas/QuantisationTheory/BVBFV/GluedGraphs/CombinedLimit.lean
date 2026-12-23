/-
Limits of states of forms combined along a reduction.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.FeynmanMaster
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SingularAverage

/-!
# Limits of states of combined forms

Each coefficient of the state of forms combined along a reduction, with the propagator shifted by
the pairs of a kernel, is one linear expression in finitely many coefficients of the state of the
forms: the number of contractions does not depend on the forms.  So if multiples of the states of
a family of forms tend coefficientwise, so do the same multiples of the combined states.

## Main results

* `QuantisationTheory.BVBFV.exists_coeff_feynmanState_combined_eq`: **one threshold for all forms.**
* `QuantisationTheory.BVBFV.tendsto_combined`
-/

open Filter Function
open scoped Manifold ContDiff Topology Classical
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type} [Fintype ι]

/-- An iterated contraction is finite linear. -/
theorem isFiniteLinear_iterate_scaledContraction
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (j : ℕ) :
    ∀ a : List (W.gaugeData.variables ι).Point,
      IsFiniteLinear fun F : List (W.gaugeData.variables ι).Point → StateRing =>
        (scaledContraction c)^[j] F a := by
  induction j with
  | zero => exact fun a => IsFiniteLinear.eval a
  | succ j ih =>
    intro a
    simp only [iterate_succ_apply']
    exact ((IsFiniteLinear.sum Finset.univ fun y _ => IsFiniteLinear.sum Finset.univ fun z _ =>
      (ih (coordinatePoint W y :: coordinatePoint W z :: a)).realSMul (c y z)).constMul
        (constantCoefficient (Complex.I / 2) 1))

/-- A substitution of a truncated exponential is finite linear. -/
theorem isFiniteLinear_comap_contractionExp
    (L : GradedMap (W'.gaugeData.variables ι) (W.gaugeData.variables ι) 0)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (N : ℕ)
    (l : List (W'.gaugeData.variables ι).Point) :
    IsFiniteLinear fun F : List (W.gaugeData.variables ι).Point → StateRing =>
      comap L (contractionExp c N F) l := by
  refine IsFiniteLinear.listSum (L.choices l) (L := fun a F => contractionExp c N F a) fun a _ => ?_
  simp only [contractionExp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact IsFiniteLinear.sum _ fun j _ =>
    (isFiniteLinear_iterate_scaledContraction c j a).constMul _

/-- It commutes with multiples. -/
theorem comap_contractionExp_smul
    (L : GradedMap (W'.gaugeData.variables ι) (W.gaugeData.variables ι) 0)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (N : ℕ) (u : StateRing)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    comap L (contractionExp c N (u • F)) = u • comap L (contractionExp c N F) := by
  have hit : ∀ j, (scaledContraction c)^[j] (u • F) = u • (scaledContraction c)^[j] F := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', iterate_succ_apply', ih, scaledContraction_smul]
  rw [show contractionExp c N (u • F) = u • contractionExp c N F by
    simp only [contractionExp, hit, Finset.smul_sum, smul_comm u], comap_smul]

variable {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ} {V : Interaction n P.M ι}

/-- **One number of contractions for all forms**: up to each order a coefficient of the combined
state is that of the state contracted a number of times that only the list and the order fix. -/
theorem exists_coeff_feynmanState_combined_eq (hV : V.IsUnimodular)
    (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K) (k : ℕ)
    (l : List (W'.gaugeData.variables ι).Point) :
    ∃ N : ℕ, ∀ (chi0 : (r : W.Res) → (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ)
      (chiDual0 : (r : W.Res) → (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ)
      (eta0 μ : (p : P.M × P.M) →
        TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
      (χ : (t : W'.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W'.deg t)]→L[ℝ] ℝ)
      (χ' : (t : W'.Res) → (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W'.deg t)]→L[ℝ] ℝ),
      (∀ p : P.M × P.M, ∀ v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ
          (Fin (n + 1)),
        μ p v = ∑ s : NeighbourPair W, K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1) *
          crossValue (chi0 s.1.1 p.1) (chiDual0 s.1.2 p.2) v) →
      (∀ (t : W'.Res) (x : P.M) (v : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
        χ t x v = ∑ r, if h : W.deg r = W'.deg t then
          M true t r * chi0 r x (v ∘ Fin.cast h) else 0) →
      (∀ (t : W'.Res) (x : P.M)
          (v : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
        χ' t x v = ∑ r, if h : W.deg r = W'.deg t then
          M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0) →
      FeynmanStateConverges V (W.gaugeData.withForms eta0 chi0 chiDual0) P.orientation
        P.boundaryOrientation →
      AgreeUpTo k
        (feynmanState V (W'.gaugeData.withForms (eta0 + μ) χ χ') P.orientation
          P.boundaryOrientation l)
        (comap (substitutionMap (componentMatrix ι M))
          (contractionExp (kernelTensor ι W K) N
            (feynmanState V (W.gaugeData.withForms eta0 chi0 chiDual0) P.orientation
              P.boundaryOrientation)) l) := by
  let L := substitutionMap (componentMatrix ι M)
  -- past this number every contraction vanishes on the lists that occur
  let bound : List (W.gaugeData.variables ι).Point → ℕ := fun a =>
    k * (∑ t, V.arity t) +
      (a.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum + 1
  refine ⟨((L.choices l).map bound).sum, fun chi0 chiDual0 eta0 μ χ χ' hμ hχ hχ' hconv => ?_⟩
  set F := feynmanState V (W.gaugeData.withForms eta0 chi0 chiDual0) P.orientation
    P.boundaryOrientation
  have hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals (G := W.gaugeData.withForms eta0 chi0 chiDual0) W.deg_le
      hconv
  have hseg : ∀ t : ℝ, FeynmanStateConverges V
      (W.gaugeData.withForms (eta0 + t • μ) chi0 chiDual0) P.orientation P.boundaryOrientation :=
    feynmanStateConverges_withForms_add (G := W.gaugeData.withForms eta0 chi0 chiDual0)
      (r := fun s : NeighbourPair W => s.1.1) (r' := fun s => s.1.2) W.deg_le (fun s => s.2) hμ
      hconv
  have hstable : ∀ a ∈ L.choices l, ∀ m, ((L.choices l).map bound).sum ≤ m →
      AgreeUpTo k (contractionExp (kernelTensor ι W K) m F a)
        (contractionExp (kernelTensor ι W K) ((L.choices l).map bound).sum F a) := by
    intro a ha m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun j _ => rfl
    | succ m hm ih =>
      intro j hj
      simp only [contractionExp, Finset.sum_range_succ, Pi.add_apply, map_add] at ih ⊢
      rw [ih j hj, add_eq_left, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => mul_eq_zero_of_right _ ?_
      rw [iterate_scaledContraction_kernelTensor hK.deg_eq hF]
      have hb : bound a ≤ ((L.choices l).map bound).sum :=
        List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem ha)
      have hp2 : p.2 ≤ k := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        omega
      have := coeff_iterate_pairContraction_eq_zero (V := V)
        (G := W.gaugeData.withForms eta0 chi0 chiDual0) (oM := P.orientation)
        (oN := P.boundaryOrientation) (c := fun s : NeighbourPair W => K s.1.1 s.1.2)
        (r := fun s => s.1.1) (r' := fun s => s.1.2) p.2 m [] a
        (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ hp2) _)
          (lt_of_lt_of_le (b := bound a) (Nat.lt_succ_self _)
            (hb.trans (hm.trans (by simp only [List.length_nil]; omega)))))
      exact this
  intro j hj
  obtain ⟨N, hN, hm⟩ := ((eventually_coeff_feynmanState_combined hV hM hK chi0 chiDual0 eta0 hμ hχ
    hχ' hseg j l).and (eventually_ge_atTop ((L.choices l).map bound).sum)).exists
  exact hN.trans (AgreeUpTo.list_sum _ (fun a ha => hstable a ha N hm) j hj)

/-- **If multiples of the states tend, so do those of the combined states.** -/
theorem tendsto_combined (hV : V.IsUnimodular) (hM : IsResidualReduction W W' M)
    (hK : IsReducedKernel W W' M K) {α : Type*} {f : Filter α}
    (chiA : α → (r : W.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ)
    (chiB : α → (r : W.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ)
    (etaA μA : α → P.PairForm n) (u : α → StateRing) (u₀ : StateRing)
    (chiC : α → (t : W'.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W'.deg t)]→L[ℝ] ℝ)
    (chiD : α → (t : W'.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W'.deg t)]→L[ℝ] ℝ)
    (hμA : ∀ a (p : P.M × P.M)
        (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
      μA a p v = ∑ s : NeighbourPair W, K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1) *
        crossValue (chiA a s.1.1 p.1) (chiB a s.1.2 p.2) v)
    (hC : ∀ a (t : W'.Res) (x : P.M) (v : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      chiC a t x v = ∑ r, if h : W.deg r = W'.deg t then
        M true t r * chiA a r x (v ∘ Fin.cast h) else 0)
    (hD : ∀ a (t : W'.Res) (x : P.M)
        (v : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      chiD a t x v = ∑ r, if h : W.deg r = W'.deg t then
        M false t r * chiB a r x (v ∘ Fin.cast (by rw [h])) else 0)
    (hconv : ∀ a, FeynmanStateConverges V (W.gaugeData.withForms (etaA a) (chiA a) (chiB a))
      P.orientation P.boundaryOrientation)
    {chi0 : (r : W.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
    {chiDual0 : (r : W.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}
    {η μ : P.PairForm n}
    {χ : (t : W'.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W'.deg t)]→L[ℝ] ℝ}
    {χ' : (t : W'.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W'.deg t)]→L[ℝ] ℝ}
    (hμ : ∀ (p : P.M × P.M)
        (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
      μ p v = ∑ s : NeighbourPair W, K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1) *
        crossValue (chi0 s.1.1 p.1) (chiDual0 s.1.2 p.2) v)
    (hχ : ∀ (t : W'.Res) (x : P.M) (v : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ t x v = ∑ r, if h : W.deg r = W'.deg t then
        M true t r * chi0 r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ (t : W'.Res) (x : P.M)
        (v : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' t x v = ∑ r, if h : W.deg r = W'.deg t then
        M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0)
    (hconv₀ : FeynmanStateConverges V (W.gaugeData.withForms η chi0 chiDual0) P.orientation
      P.boundaryOrientation)
    (hlim : ∀ (l : List (W.gaugeData.variables ι).Point) k e, Tendsto
      (fun a => seriesCoefficient k e (u a * feynmanState V
        (W.gaugeData.withForms (etaA a) (chiA a) (chiB a)) P.orientation
          P.boundaryOrientation l)) f
      (𝓝 (seriesCoefficient k e (u₀ * feynmanState V (W.gaugeData.withForms η chi0 chiDual0)
        P.orientation P.boundaryOrientation l))))
    (l : List (W'.gaugeData.variables ι).Point) (k : ℕ) (e : ℤ) :
    Tendsto (fun a => seriesCoefficient k e (u a * feynmanState V
        (W'.gaugeData.withForms (etaA a + μA a) (chiC a) (chiD a)) P.orientation
          P.boundaryOrientation l)) f
      (𝓝 (seriesCoefficient k e (u₀ * feynmanState V (W'.gaugeData.withForms (η + μ) χ χ')
        P.orientation P.boundaryOrientation l))) := by
  obtain ⟨N, hN⟩ := exists_coeff_feynmanState_combined_eq hV hM hK k l
  let L := substitutionMap (componentMatrix ι M)
  have hval : ∀ (v : StateRing) {A : StateRing}
      {F : List (W.gaugeData.variables ι).Point → StateRing},
      AgreeUpTo k A (comap L (contractionExp (kernelTensor ι W K) N F) l) →
      seriesCoefficient k e (v * A) =
        seriesCoefficient k e (comap L (contractionExp (kernelTensor ι W K) N (v • F)) l) :=
    fun v A F h => by
      rw [seriesCoefficient, h.mul_left v k le_rfl, comap_contractionExp_smul, seriesCoefficient,
        Pi.smul_apply, smul_eq_mul]
  have h := (isFiniteLinear_comap_contractionExp L (kernelTensor ι W K) N l).tendsto
    (X := fun a => u a • feynmanState V (W.gaugeData.withForms (etaA a) (chiA a) (chiB a))
      P.orientation P.boundaryOrientation)
    (Y := u₀ • feynmanState V (W.gaugeData.withForms η chi0 chiDual0) P.orientation
      P.boundaryOrientation) hlim k e
  rw [hval u₀ (hN chi0 chiDual0 η μ χ χ' hμ hχ hχ' hconv₀)]
  exact h.congr fun a => (hval (u a) (hN (chiA a) (chiB a) (etaA a) (μA a) (chiC a) (chiD a)
    (hμA a) (hC a) (hD a) (hconv a))).symm

end QuantisationTheory.BVBFV
