/-
A polynomial path of propagators gives a change of data.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.EmptyBoundary
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.ExcessRaising
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedPath
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PathRelation
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PathSymmetry
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateChange
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateFlow
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.TimeKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Master

/-!
# The change of data along a polynomial path of propagators

Along a polynomial path of propagators let the kernels of `Ω` and of the collapses with a mark keep
the symmetric functionals of the boundary fields, and let `dΩ/dt = [τ, Ω]` there at natural times.
Residual fields are spectators, so the same holds next to them, and the flow of the generators of
the marked faces is a change of states from one end to the other.

## Main results

* `QuantisationTheory.BVBFV.coeff_commutator_lift`: the equation next to residual fields.
* `QuantisationTheory.BVBFV.exists_isStateChange_polynomialPath`: **the change of data.**
-/

open scoped Manifold ContDiff Polynomial
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {lam : P.PairForm q} {oN : Manifold.Orientation (𝓡 n) P.N}

/-- **The commutator equation next to residual fields.** -/
theorem coeff_commutator_lift (hn : n ≠ 0) (hA : IsClopen G.aPart) {η : P.PairForm n}
    {κ' : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)} {j : ℕ}
    (hΩ : ∀ (K : ℕ) (g : List ((G.boundaryData G.eta).variables ι).Point → StateRing),
      IsSymmetricFunctional g → IsSymmetricFunctional (G := G.boundaryData G.eta) fun U =>
        listKernelValue (operatorKernel V (G.boundaryData η) oN K U) g)
    (hτ : ∀ (K : ℕ) (g : List ((G.boundaryData G.eta).variables ι).Point → StateRing),
      IsSymmetricFunctional g → IsSymmetricFunctional (G := G.boundaryData G.eta) fun U =>
        listKernelValue (markedKernel V (G.boundaryData η) lam oN K U) g)
    (h : ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      IsWordSymmetric (G.boundaryData G.eta) x → ∀ U,
      PowerSeries.coeff j (collapseField κ' x U) = PowerSeries.coeff j
        (collapseField (markedKernel V (G.boundaryData η) lam oN j)
            (truncatedOperator (G.boundaryData η) V hA oN j x) U -
          truncatedOperator (G.boundaryData η) V hA oN j
            (collapseField (markedKernel V (G.boundaryData η) lam oN j) x) U))
    {f : List (G.variables ι).Point → StateRing} (hf : IsSymmetricFunctional f)
    (l : List (G.variables ι).Point) :
    PowerSeries.coeff j (collapseField (liftKernel G κ') f l) = PowerSeries.coeff j
      (collapseField (markedKernel V { G with eta := η } lam oN j)
          (truncatedOperator { G with eta := η } V hA oN j f) l -
        truncatedOperator { G with eta := η } V hA oN j
          (collapseField (markedKernel V { G with eta := η } lam oN j) f) l) := by
  set s : StateRing := (boundarySortingSign (G := G) G.eta l : StateRing)
  set m := l.filterMap (boundaryPart? G G.eta)
  set x := f ∘ withResidualTail (G := G) G.eta l with hx
  have hmark : ∀ {F : List (G.variables ι).Point → StateRing},
      F ∈ formalFunctionals (G.variables ι) StateRing → ∀ l',
      collapseField (markedKernel V { G with eta := η } lam oN j) F l' =
        (boundarySortingSign (G := G) G.eta l' : StateRing) *
          collapseField (markedKernel V (G.boundaryData η) lam oN j)
            (F ∘ withResidualTail (G := G) G.eta l')
            (l'.filterMap (boundaryPart? G G.eta)) := by
    intro F hF l'
    rw [collapseField_markedKernel_eq_lift]
    exact (collapseField_liftKernel_with_eta G η
      (markedKernel V (G.boundaryData η) lam oN j) F l').trans
        (collapseField_liftKernel_eq (G := G) _ hF l')
  -- on a list of boundary entries followed by the residual ones of `l`
  have htail : ∀ (y : List (G.variables ι).Point → StateRing)
      (Φ : (List ((G.boundaryData G.eta).variables ι).Point → StateRing) →
        List ((G.boundaryData G.eta).variables ι).Point → StateRing) b,
      (boundarySortingSign (G := G) G.eta (withResidualTail (G := G) G.eta l b) : StateRing) *
          Φ (y ∘ withResidualTail (G := G) G.eta (withResidualTail (G := G) G.eta l b))
            ((withResidualTail (G := G) G.eta l b).filterMap (boundaryPart? G G.eta)) =
        Φ (y ∘ withResidualTail (G := G) G.eta l) b := by
    intro y Φ b
    rw [boundarySortingSign_withResidualTail, filterMap_withResidualTail,
      withResidualTail_withResidualTail, Int.cast_one, one_mul]
  have hx' : IsSymmetricFunctional x :=
    ⟨mem_formalFunctionals_inclusion_append G hf.1 _, isWordSymmetric_inclusion_append G hf.2 _⟩
  have hΩf := isSymmetricFunctional_boundaryOperator_with_eta hn hA hΩ hf
  have hτf := isSymmetricFunctional_markedSeries hn hτ hf
  have hag : ∀ (H : GaugeData n P.M P.N) (hH : IsClopen H.aPart)
      (F : List (H.variables ι).Point → StateRing) k,
      AgreeUpTo j (boundaryOperator V H oN F k) (truncatedOperator H V hH oN j F k) :=
    fun H hH F => agreeUpTo_boundaryOperator H hH V hn oN j F
  have hcut : ∀ (H : GaugeData n P.M P.N) (hH : IsClopen H.aPart)
      (F F' : List (H.variables ι).Point → StateRing), (∀ k, AgreeUpTo j (F k) (F' k)) → ∀ k,
      AgreeUpTo j (boundaryOperator V H oN F k) (truncatedOperator H V hH oN j F' k) := by
    intro H hH F F' hFF' k i hi
    rw [hag H hH F k i hi]
    simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
    exact congrArg₂ (· + ·) ((AgreeUpTo.derivation _ hFF' k).mul_left _ i hi)
      (AgreeUpTo.collapseField _ hFF' k i hi)
  have h₁ : PowerSeries.coeff j (collapseField (markedKernel V { G with eta := η } lam oN j)
      (truncatedOperator { G with eta := η } V hA oN j f) l) =
      PowerSeries.coeff j (s * collapseField (markedKernel V (G.boundaryData η) lam oN j)
        (truncatedOperator (G.boundaryData η) V hA oN j x) m) := by
    rw [← AgreeUpTo.collapseField _ (hag { G with eta := η } hA f) l j le_rfl, hmark hΩf.1 l]
    refine AgreeUpTo.mul_left (AgreeUpTo.collapseField _ (fun b => ?_) m) _ j le_rfl
    intro i hi
    have e₁ := (boundaryOperator_eq_extend_eta G hA V oN η hn hf.1
      (withResidualTail (G := G) G.eta l b)).trans
        (htail f (boundaryOperator V (G.boundaryData η) oN) b)
    refine (congrArg (PowerSeries.coeff i) e₁).trans ?_
    exact hag (G.boundaryData η) hA x b i hi
  have h₂ : PowerSeries.coeff j (truncatedOperator { G with eta := η } V hA oN j
      (collapseField (markedKernel V { G with eta := η } lam oN j) f) l) =
      PowerSeries.coeff j (s * truncatedOperator (G.boundaryData η) V hA oN j
        (collapseField (markedKernel V (G.boundaryData η) lam oN j) x) m) := by
    rw [← hcut { G with eta := η } hA (markedSeries V { G with eta := η } lam oN f) _
      (agreeUpTo_markedSeries (G := { G with eta := η }) hn j f) l j le_rfl,
      boundaryOperator_eq_extend_eta G hA V oN η hn hτf.1]
    refine AgreeUpTo.mul_left (hcut (G.boundaryData η) hA _ _ (fun b i hi => ?_) m) _ j le_rfl
    exact (agreeUpTo_markedSeries (G := { G with eta := η }) hn j f
      (withResidualTail (G := G) G.eta l b) i hi).trans (congrArg (PowerSeries.coeff i)
        ((hmark hf.1 _).trans
          (htail f (collapseField (markedKernel V (G.boundaryData η) lam oN j)) b)))
  rw [map_sub, h₁, h₂, ← map_sub, ← mul_sub, collapseField_liftKernel_eq _ hf.1]
  simp only [← map_intCast (PowerSeries.C (R := LaurentPolynomial ℂ)), s, PowerSeries.coeff_C_mul]
  exact congrArg (_ * ·) (h x hx'.1 hx'.2 m)

omit [Fintype ι] in
/-- The operators of the faces with a mark raise the excess if every vertex has more `A` than
`B`. -/
theorem mem_excessRaising_of_eq_markedCoefficient {hA : IsClopen G.aPart}
    {L : OperatorCoefficients n P.N ι} (hL : L = markedCoefficient V G hA lam oN) {ρ : Type}
    {deg : ρ → ℕ} {T : StateOperator P ι deg} (hT : ∀ F l e, ((T F).1 l).coeff e =
      seriesOperator P.boundaryOrientation L F.1 l e) :
    T ∈ ⨅ _ : HasMoreA V.field, excessRaising P ι deg :=
  (Submodule.mem_iInf _).2 fun hV =>
    mem_excessRaising (hL ▸ hasMoreLetters_markGenerator hV hA _) hT

open Classical in
/-- **The change of data along a polynomial path**, with the generators and their flow. -/
theorem exists_isStateChange_polynomialPath (W : ResidualSpace P) (hn : n ≠ 0)
    (h3 : ∀ t, 3 ≤ V.arity t) (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n) {D : ℕ}
    {e : Fin D → P.PairForm n} (he : ∀ i, IsSmoothOnTwoPoints P (e i))
    (h0 : ∑ i : Fin D, (0 : ℝ) ^ (i : ℕ) • e i = W.propagator)
    {η₁ : P.PairForm n} (h1 : ∑ i : Fin D, (1 : ℝ) ^ (i : ℕ) • e i = η₁)
    (hwords : ∀ η : P.PairForm n, HasBoundedWords V { W.gaugeData with eta := η })
    (hB : ∀ t : ℝ, ∃ B, IsBoundaryEndomorphism V W (∑ i : Fin D, t ^ (i : ℕ) • e i) B)
    (hΩ : ∀ (t : ℝ) (K : ℕ)
      (g : List ((W.gaugeData.boundaryData W.propagator).variables ι).Point → StateRing),
      IsSymmetricFunctional g →
        IsSymmetricFunctional (G := W.gaugeData.boundaryData W.propagator) fun U =>
          listKernelValue (operatorKernel V (W.gaugeData.boundaryData
            (∑ i : Fin D, t ^ (i : ℕ) • e i)) P.boundaryOrientation K U) g)
    (hτ : ∀ (t : ℝ) (K : ℕ)
      (g : List ((W.gaugeData.boundaryData W.propagator).variables ι).Point → StateRing),
      IsSymmetricFunctional g →
        IsSymmetricFunctional (G := W.gaugeData.boundaryData W.propagator) fun U =>
          listKernelValue (markedKernel V (W.gaugeData.boundaryData
            (∑ i : Fin D, t ^ (i : ℕ) • e i)) lam P.boundaryOrientation K U) g)
    (hcomm : ∀ (K m : ℕ) (κ : ℕ → List ((W.gaugeData.boundaryData W.propagator).variables ι).Point →
        List (StateRing × List ((W.gaugeData.boundaryData W.propagator).variables ι).Point)),
      (∀ i, IsWordKernel (W.gaugeData.boundaryData W.propagator) (κ i)) →
      (∀ S i, m ≤ i → κ i S = []) →
      (∀ (t : ℝ) (S : List ((W.gaugeData.boundaryData W.propagator).variables ι).Point),
        ∀ g ∈ formalFunctionals ((W.gaugeData.boundaryData W.propagator).variables ι) StateRing,
          listKernelValue (operatorKernel V (W.gaugeData.boundaryData
              (∑ i : Fin D, t ^ (i : ℕ) • e i)) P.boundaryOrientation K S) g =
            ∑ i ∈ Finset.range m, t ^ i • listKernelValue (κ i S) g) →
      ∀ r : ℕ,
      ∀ x ∈ formalFunctionals ((W.gaugeData.boundaryData W.propagator).variables ι) StateRing,
        IsWordSymmetric (W.gaugeData.boundaryData W.propagator) x → ∀ U, ∀ j ≤ K,
          PowerSeries.coeff j (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
              (mapKernel timeDeriv (timeKernel κ fun _ => m))) x U) =
            PowerSeries.coeff j
              (collapseField (markedKernel V (W.gaugeData.boundaryData
                    (∑ i : Fin D, (r : ℝ) ^ (i : ℕ) • e i)) lam P.boundaryOrientation K)
                  (truncatedOperator (W.gaugeData.boundaryData
                    (∑ i : Fin D, (r : ℝ) ^ (i : ℕ) • e i)) V P.isClopen_aPart
                      P.boundaryOrientation K x) U -
                truncatedOperator (W.gaugeData.boundaryData
                  (∑ i : Fin D, (r : ℝ) ^ (i : ℕ) • e i)) V P.isClopen_aPart
                    P.boundaryOrientation K (collapseField (markedKernel V (W.gaugeData.boundaryData
                      (∑ i : Fin D, (r : ℝ) ^ (i : ℕ) • e i)) lam P.boundaryOrientation K) x) U)) :
    ∃ L : ℕ → OperatorCoefficients n P.N ι, IsPolynomialGenerator P.aPart L ∧
      (∀ t : ℝ, timeCoefficient L t = markedCoefficient V
        { W.gaugeData with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } P.isClopen_aPart lam
          P.boundaryOrientation) ∧
      ∀ φ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation,
        ∃ ψ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation,
          IsOrderSum (flowTerm (fun i F =>
            functionalOfValues (seriesOperator P.boundaryOrientation (L i) F)) φ) ψ ∧
          (IsFormalImage (masterOperator V W.gaugeData P.boundaryOrientation) φ 0 →
            IsStateChange V W W.propagator η₁ φ ψ) := by
  set G := W.gaugeData
  set oN := P.boundaryOrientation
  have hA : IsClopen G.aPart := P.isClopen_aPart
  have hincl : G.incl = P.incl := rfl
  have hsmooth : ∀ t : ℝ, IsSmoothOnTwoPoints P (∑ i : Fin D, t ^ (i : ℕ) • e i) :=
    fun t => isSmoothOnTwoPoints_sum _ _ fun i => he i
  obtain ⟨L, hL, hLt⟩ := exists_markedCoefficient_polynomial (V := V) (G := G) (oN := oN) hincl hA
    hlam hq h3 (hwords G.eta) he
  choose κ hκw _hκb hκS using fun K =>
    exists_operatorKernel_polynomial V (G.boundaryData G.eta) hincl hA he oN K
  choose τ _hτw _hτb _hτe hτS using fun K =>
    exists_markedKernel_polynomial V (G.boundaryData G.eta) hincl hA hlam hq he oN K
  set η : ℝ → P.PairForm n := fun t => ∑ i : Fin D, t ^ (i : ℕ) • e i with hη
  have hκ : ∀ (K : ℕ) (S : List ((G.boundaryData G.eta).variables ι).Point),
      (∀ i, K * (maxArity V * D) + 1 ≤ i → κ K i S = []) ∧
        ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ t : ℝ,
          listKernelValue (operatorKernel V (G.boundaryData (η t)) oN K S) g =
            ∑ i ∈ Finset.range (K * (maxArity V * D) + 1),
              t ^ i • listKernelValue (κ K i S) g := fun K S => by
    rw [← mul_assoc]
    exact hκS K S
  have hsym : ∀ (t : ℝ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
      IsSymmetricFunctional (G := G) (boundaryOperator V { G with eta := η t } oN f) :=
    fun t f hf => isSymmetricFunctional_boundaryOperator_with_eta hn hA (hΩ t) hf
  have heq : ∀ (r j : ℕ) (f : List (G.variables ι).Point → StateRing),
      IsSymmetricFunctional f → ∀ l,
      PowerSeries.coeff j (collapseField (liftKernel G (derivativeKernel (κ j) (r : ℝ)
          fun _ => j * (maxArity V * D) + 1)) f l) =
        PowerSeries.coeff j
          (collapseField (markedKernel V { G with eta := η r } lam oN j)
              (truncatedOperator { G with eta := η r } V hA oN j f) l -
            truncatedOperator { G with eta := η r } V hA oN j
              (collapseField (markedKernel V { G with eta := η r } lam oN j) f) l) := by
    intro r j f hf l
    refine coeff_commutator_lift hn hA (hΩ r) (hτ r) (fun x hx hw U => ?_) hf l
    have e' : collapseField (derivativeKernel (κ j) (r : ℝ)
        fun _ => j * (maxArity V * D) + 1) x U =
        collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
          (mapKernel timeDeriv (timeKernel (κ j) fun _ => j * (maxArity V * D) + 1))) x U := by
      rw [← map_natCast (algebraMap ℝ (LaurentPolynomial ℂ)) r]
      exact (splitSum_congr fun S T _ =>
        listKernelValue_evalTime_timeDeriv_timeKernel _ _ _ (hκ j S).1 _).symm
    rw [e']
    exact hcomm j _ (κ j) (hκw j) (fun S i hi => (hκ j S).1 i hi)
      (fun t S g hg => (hκ j S).2 g hg t) r x hx hw U j le_rfl
  obtain ⟨hkeep, hder⟩ := exists_pathOperator_commutator V G hA κ τ hκ
    (mτ := fun K _ => K * maxArity V * D + 1) (fun K S => hτS K S) hn h3 hincl hsmooth hlam hq
    (fun t => hwords (η t)) hsym
    (fun t f hf => isSymmetricFunctional_markedSeries hn (hτ t) hf) heq hL hLt
  have hfam := isOrderFamily_pathOperator hA hκ hn h3 hsym
  choose B hB using hB
  have hsum : ∀ (t : ℝ) (F : boundedOrderStates ι W.Res P.aPart W.deg oN),
      IsOrderSum (fun i => (HahnSeries.C ((t : ℂ) ^ i) : LaurentSeries ℂ) •
        pathOperator G hA κ i F.1) (B t F).1 := fun t F => by
    have hF := mem_boundedSymmetric_of_mem_boundedOrderStates F.2
    obtain ⟨c, hc⟩ := hF.1.2
    obtain ⟨S, hS⟩ := hfam.exists_isOrderSum_pow hF hc t
    have hi := isFormalImage_of_isOrderSum_pathOperator G hA κ V oN hκ hn h3 hF.1.1 hc t hS
    rwa [show S = (B t F).1 from funext fun l => HahnSeries.ext (funext fun e =>
      (hi l e).2.trans (hB t F l e).2.symm)] at hS
  have hB₀ : IsBoundaryEndomorphism V W W.propagator (B 0) := h0 ▸ hB 0
  refine ⟨L, hL, hLt, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, hj⟩ := exists_areJoined_flow W (Nat.pos_of_ne_zero hn) hL
    (fun t _ => mem_excessRaising_of_eq_markedCoefficient (hLt t)) hkeep hfam hder
    (D := (HahnSeries.single 2 1 : LaurentSeries ℂ) • stateLaplacian ι W) (fun _ => rfl) hsum
    ⟨φ, hφ⟩
  refine ⟨ψ, ψ.2, hψ, fun hφc => ⟨⟨B 0, B 1, ⟨φ, hφ⟩, ψ, hB₀, h1 ▸ hB 1, rfl, rfl,
    hj (hB₀.eq_of_isFormalImage hφc)⟩, fun hN => ?_⟩⟩
  rw [hψ.eq (isOrderSum_flowTerm_of_isEmpty oN hφ.1.1 L), sub_self]
  exact hB₀.isExactState_zero

end QuantisationTheory.BVBFV
