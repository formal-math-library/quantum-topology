/-
The kernels of the boundary operator and of the marked faces along a polynomial family.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.TimeKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.KernelDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.KernelPolynomial
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Master

/-!
# Time kernels along a polynomial family of propagators

From the coefficient kernels of `exists_operatorKernel_polynomial` and
`exists_markedKernel_polynomial`, one kernel over series with polynomials in the time for each
order; their values at natural times are those of `Ω` and of the marked faces.

## Main results

* `QuantisationTheory.BVBFV.exists_operatorTimeKernels`: the kernels `κ` of `Ω_t`.
* `QuantisationTheory.BVBFV.exists_markedTimeKernels`: the kernels `τ` of `τ_t`.
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open FieldTheoryResults.BVBFV

section Field

variable {W : GradedSpace.{0}} {κ : ℕ → List W.Point → List (StateRing × List W.Point)} {m : ℕ}

/-- A formal functional with variables put behind is formal. -/
theorem formalFunctionals_append {g : List W.Point → StateRing}
    (hg : g ∈ formalFunctionals W StateRing) (T : List W.Point) :
    (fun m => g (m ++ T)) ∈ formalFunctionals W StateRing :=
  ⟨fun pre post i v v' => by simpa using hg.1 pre (post ++ T) i v v',
    fun pre post i c v => by simpa using hg.2.1 pre (post ++ T) i c v,
    fun pre post x y => by simpa using hg.2.2 pre (post ++ T) x y⟩

/-- A natural time is a real time. -/
theorem mapKernel_evalTime_natCast (r : ℕ) :
    mapKernel (evalTime (r : LaurentPolynomial ℂ)) (timeKernel κ fun _ => m) =
      weightedKernel κ (fun i => (r : ℝ) ^ i) fun _ => m := by
  rw [← mapKernel_evalTime_timeKernel, map_natCast]

/-- The values of a time kernel at a natural time. -/
theorem listKernelValue_timeKernel_natCast (r : ℕ) (S : List W.Point)
    (g : List W.Point → StateRing) :
    listKernelValue (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (timeKernel κ fun _ => m) S) g =
      ∑ i ∈ Finset.range m, (r : ℝ) ^ i • listKernelValue (κ i S) g := by
  rw [mapKernel_evalTime_natCast, listKernelValue_weightedKernel]

/-- Time kernels of even kernels are even at every natural time. -/
theorem isEvenKernel_timeKernel_natCast {g : List W.Point → StateRing}
    (h : ∀ i, IsEvenKernel (κ i) g) (r : ℕ) :
    IsEvenKernel (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (timeKernel κ fun _ => m)) g := by
  rw [mapKernel_evalTime_natCast]
  intro S c hc
  obtain ⟨i, -, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  exact h i S d hd

end Field

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {D : ℕ} {e : Fin D → P.PairForm n}
  (hn : n ≠ 0) (hincl : G.incl = P.incl) (hA : IsClopen G.aPart)
  (he : ∀ i, IsSmoothOnTwoPoints P (e i)) (oN : Manifold.Orientation (𝓡 n) P.N)

include hincl hA he

/-- **The kernels of `Ω_t`**: a time kernel for each order whose values at natural times are those
of the boundary operator, the orders agreeing. -/
theorem exists_operatorTimeKernels :
    ∃ (κ : ℕ → ℕ → List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point))
      (m : ℕ → ℕ),
      (∀ K i, IsWordKernel G (κ K i)) ∧
      (∀ K i S, ∀ c ∈ κ K i S, ∀ j, j = 0 ∨ K < j → PowerSeries.coeff j c.1 = 0) ∧
      (∀ K S i, m K ≤ i → κ K i S = []) ∧
      (∀ (K : ℕ) (t : ℝ) (S : List (G.variables ι).Point),
        ∀ g ∈ formalFunctionals (G.variables ι) StateRing,
          listKernelValue (operatorKernel V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i }
              oN K S) g =
            ∑ i ∈ Finset.range (m K), t ^ i • listKernelValue (κ K i S) g) ∧
      ∀ (r i : ℕ), ∀ x ∈ formalFunctionals (G.variables ι) StateRing, ∀ l,
        PowerSeries.coeff i (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
            (timeKernel (κ i) fun _ => m i)) x l) =
          PowerSeries.coeff i (collapseField (operatorKernel V
            { G with eta := ∑ i : Fin D, (r : ℝ) ^ (i : ℕ) • e i } oN i) x l) := by
  choose κ hw hb hS using fun K => exists_operatorKernel_polynomial V G hincl hA he oN K
  refine ⟨κ, fun K => K * maxArity V * D + 1, hw, hb, fun K S i hi => (hS K S).1 i hi,
    fun K t S g hg => (hS K S).2 g hg t, fun r i x hx l => congrArg _ ?_⟩
  rw [collapseField, collapseField]
  refine splitSum_congr fun S T _ => ?_
  rw [listKernelValue_timeKernel_natCast]
  exact ((hS i S).2 _ (formalFunctionals_append hx T) r).symm

variable {q : ℕ} {lam : P.PairForm q} (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)

include hn hlam hq

/-- **The kernels of `τ_t`**: a time kernel for each order whose values at natural times are those
of the faces with a mark, the orders agreeing, of degree zero. -/
theorem exists_markedTimeKernels :
    ∃ (τ : ℕ → ℕ → List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point))
      (m : ℕ → ℕ),
      (∀ K i, IsWordKernel G (τ K i)) ∧
      (∀ K i S, ∀ c ∈ τ K i S, ∀ j, j = 0 ∨ K < j → PowerSeries.coeff j c.1 = 0) ∧
      (∀ K i, ∀ g ∈ formalFunctionals (G.variables ι) StateRing, IsEvenKernel (τ K i) g) ∧
      (∀ (r K : ℕ) (S : List (G.variables ι).Point),
        ∀ g ∈ formalFunctionals (G.variables ι) StateRing,
          listKernelValue (mapKernel (evalTime (r : LaurentPolynomial ℂ))
              (timeKernel (τ K) fun _ => m K) S) g =
            listKernelValue (markedKernel V
              { G with eta := ∑ i : Fin D, (r : ℝ) ^ (i : ℕ) • e i } lam oN K S) g) ∧
      ∀ (r i K : ℕ), i ≤ K → ∀ x ∈ formalFunctionals (G.variables ι) StateRing, ∀ l,
        PowerSeries.coeff i (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
            (timeKernel (τ i) fun _ => m i)) x l) =
          PowerSeries.coeff i (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
            (timeKernel (τ K) fun _ => m K)) x l) := by
  choose τ hw hb heven hS using
    fun K => exists_markedKernel_polynomial V G hincl hA hlam hq he oN K
  have hval : ∀ (r K : ℕ) (S : List (G.variables ι).Point),
      ∀ g ∈ formalFunctionals (G.variables ι) StateRing,
        listKernelValue (mapKernel (evalTime (r : LaurentPolynomial ℂ))
            (timeKernel (τ K) fun _ => K * maxArity V * D + 1) S) g =
          listKernelValue (markedKernel V
            { G with eta := ∑ i : Fin D, (r : ℝ) ^ (i : ℕ) • e i } lam oN K S) g :=
    fun r K S g hg => by
      rw [listKernelValue_timeKernel_natCast]
      exact ((hS K S).2 g hg r).symm
  refine ⟨τ, fun K => K * maxArity V * D + 1, hw, hb, heven, hval, fun r i K hiK x hx l => ?_⟩
  have hc : ∀ j, collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
      (timeKernel (τ j) fun _ => j * maxArity V * D + 1)) x l =
      collapseField (markedKernel V
        { G with eta := ∑ i : Fin D, (r : ℝ) ^ (i : ℕ) • e i } lam oN j) x l := fun j =>
    splitSum_congr fun S T _ => hval r j S _ (formalFunctionals_append hx T)
  have hj : ∀ {j : ℕ} (hij : i ≤ j), PowerSeries.coeff i (collapseField (markedKernel V
      { G with eta := ∑ i : Fin D, (r : ℝ) ^ (i : ℕ) • e i } lam oN j) x l) = _ := fun hij =>
    coeff_collapseField_markedKernel (V := V)
      (G := { G with eta := ∑ i : Fin D, (r : ℝ) ^ (i : ℕ) • e i }) lam hn oN hij x l
  exact ((congrArg (PowerSeries.coeff i) (hc i)).trans (hj le_rfl)).trans
    ((congrArg (PowerSeries.coeff i) (hc K)).trans (hj hiK)).symm

end QuantisationTheory.BVBFV

end
