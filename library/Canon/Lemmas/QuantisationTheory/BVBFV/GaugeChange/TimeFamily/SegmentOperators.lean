/-
The transport along a polynomial family of propagators.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.SegmentKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Ends

/-!
# The transport along a polynomial family

Along `η_t = ∑ tⁱ eᵢ` the marked faces give operators `τ_t` with `dΩ_t/dt = [τ_t, Ω_t]`.  Their path
ordered exponential conjugates the boundary operators of the two ends, and its extension to all
variables transports `ħ² Δ + Ω_t`.

## Main results

* `QuantisationTheory.BVBFV.extendToResidual_with_eta`
* `QuantisationTheory.BVBFV.pathExponential_extendTime`
* `QuantisationTheory.BVBFV.exists_segmentTransport`: the conjugation and the transport.
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open FieldTheoryResults.BVBFV

section Degree

variable {W : GradedSpace.{0}}

/-- A collapsing field of degree zero keeps the degrees. -/
theorem hasDegree_collapseField_of_even
    {κ : List W.Point → List (StateRing × List W.Point)} {f : List W.Point → StateRing}
    (hκ : IsEvenKernel κ f) {m : ℤ} (hf : HasDegree m f) :
    HasDegree m (collapseField κ f) := fun l hl => by
  rw [collapseField, splitSum_congr (Ψ := fun _ _ => 0) fun S U hdeg => ?_]
  · simp [splitSum]
  refine List.sum_eq_zero fun t ht => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
  rcases (hκ S c hc).2 with hd | hz
  · refine mul_eq_zero_of_right _ (hf _ ?_)
    rw [listDegree_append, hd]
    omega
  · exact mul_eq_zero_of_right _ (by simpa using hz [] U)

end Degree

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type}

section Extension

variable {G : GaugeData n M N}
  {η η' : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- `u ⊗ 1` does not see the propagator of the boundary variables. -/
theorem extendToResidual_with_eta
    (u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing)
    (F : List (G.variables ι).Point → StateRing) :
    extendToResidual G η u F = extendToResidual G η' u F := by
  have h : boundaryPart? G (ι := ι) η = boundaryPart? G η' := by
    funext x
    obtain ⟨_ | c, α⟩ := x <;> rfl
  have h' : boundaryInclusion G (ι := ι) η = boundaryInclusion G η' := by
    funext x
    obtain ⟨⟨_, _, e⟩ | c, α⟩ := x
    · exact (e : Empty).elim
    · rfl
  unfold extendToResidual
  rw [h, h']
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The exponential of an extension is the extension of the exponential.** -/
theorem pathExponential_extendTime
    {Z : (List ((G.boundaryData η).variables ι).Point →
        PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
      (List ((G.boundaryData η).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}
    (hZ : ∀ F l, PowerSeries.constantCoeff (Z F l) = 0)
    {Ψ : List (G.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (G.variables ι) StateRing) :
    pathExponential (extendTime η Z) Ψ = extendToResidual G η (pathExponential Z) Ψ :=
  funext fun l => by
    refine pathExponential_extend (Z := Z) hZ (s := boundarySortingSign η)
      (p := fun l => l.filterMap (boundaryPart? G η)) (τ := withResidualTail η)
      (fun F l => rfl) (fun l b => boundarySortingSign_withResidualTail η l b)
      (fun l b => filterMap_withResidualTail η l b)
      (fun l b => withResidualTail_withResidualTail η l b) (fun l => ?_) l
    rw [apply_eq_sortingSign_mul_filter hΨ (fun x => (boundaryPart? G η x).isSome) l,
      withResidualTail, map_boundaryInclusion_filterMap]
    simp [boundarySortingSign]

end Extension

section Keeps

variable {G : GaugeData n M N}
  {τ : ℕ → List (G.variables ι).Point →
    List (PowerSeries (LaurentPolynomial ℂ)[X] × List (G.variables ι).Point)}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- At natural times the limit of the fields gives symmetric functionals when they do. -/
theorem isSymmetricFunctional_timeValue_fieldFamily {a : LaurentPolynomial ℂ}
    (hτ : ∀ i K, i ≤ K → ∀ x ∈ formalFunctionals (G.variables ι) StateRing, ∀ l,
      PowerSeries.coeff i (collapseField (mapKernel (evalTime a) (τ i)) x l) =
        PowerSeries.coeff i (collapseField (mapKernel (evalTime a) (τ K)) x l))
    (hsymm : ∀ (K : ℕ) (g : List (G.variables ι).Point → StateRing), IsSymmetricFunctional g →
      IsSymmetricFunctional fun U => listKernelValue (mapKernel (evalTime a) (τ K) U) g)
    {x : List (G.variables ι).Point → StateRing} (hx : IsSymmetricFunctional x) :
    IsSymmetricFunctional (timeValue (fieldFamily τ) a x) := by
  have h : ∀ K, ∃ y, IsSymmetricFunctional y ∧
      EqUpTo K y (timeValue (fieldFamily τ) a x) :=
    fun K => ⟨_, isSymmetricFunctional_collapseField (hsymm K) hx,
      fun l j hj => (coeff_timeValue_fieldFamily hτ hx.1 hj.le l).symm⟩
  exact ⟨mem_formalFunctionals_of_eqUpTo fun K => ⟨_, (h K).choose_spec.1.1, (h K).choose_spec.2⟩,
    mem_wordSymmetricSubmodule_of_eqUpTo G fun K =>
      ⟨_, (h K).choose_spec.1.2, (h K).choose_spec.2⟩⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A family has a degree when its values at natural times have it. -/
theorem hasDegree_of_evalTime {m : ℤ}
    {F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (h : ∀ r : ℕ, HasDegree m (evalTime (r : LaurentPolynomial ℂ) ∘ F)) : HasDegree m F :=
  fun l hl => eq_of_evalTime_eq fun r => (h r l hl).trans (map_zero _).symm

end Keeps

variable {P : PolarisedManifold n} {V : Interaction n P.M ι} [Fintype ι]
  {G : GaugeData n P.M P.N} {D : ℕ} {e : Fin D → P.PairForm n}
  (hn : n ≠ 0) (hincl : G.incl = P.incl) (hA : IsClopen G.aPart)
  (he : ∀ i, IsSmoothOnTwoPoints P (e i)) (oN : Manifold.Orientation (𝓡 n) P.N)
  {q : ℕ} {lam : P.PairForm q} (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
  {η : ℕ → P.PairForm n} (hη : ∀ r, η r = ∑ i : Fin D, (r : ℝ) ^ (i : ℕ) • e i)

include hn hincl hA he hlam hq hη

/-- **The transport along the family**, when `Ω_t` and `τ_t` keep the symmetric functionals and
`dΩ_t/dt = [τ_t, Ω_t]`: a boundary operator `Z` whose path ordered exponential conjugates the
boundary operators of the ends, and the transported family `ħ² Δ + Ω_t`. -/
theorem exists_segmentTransport
    (hΩ : ∀ r, ∀ g : List ((G.boundaryData G.eta).variables ι).Point → StateRing,
      IsSymmetricFunctional g →
        IsSymmetricFunctional (boundaryOperator V (G.boundaryData (η r)) oN g))
    (hsymm : ∀ r K, ∀ g : List ((G.boundaryData G.eta).variables ι).Point → StateRing,
      IsSymmetricFunctional g → IsSymmetricFunctional fun U =>
        listKernelValue (markedKernel V (G.boundaryData (η r)) lam oN K U) g)
    (hcomm : ∀ (K m : ℕ) (κ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
        List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)),
      (∀ i, IsWordKernel (G.boundaryData G.eta) (κ i)) → (∀ S i, m ≤ i → κ i S = []) →
      (∀ (t : ℝ) (S : List ((G.boundaryData G.eta).variables ι).Point),
        ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
          listKernelValue (operatorKernel V
              (G.boundaryData (∑ i : Fin D, t ^ (i : ℕ) • e i)) oN K S) g =
            ∑ i ∈ Finset.range m, t ^ i • listKernelValue (κ i S) g) →
      ∀ r : ℕ, ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
        IsWordSymmetric (G.boundaryData G.eta) x → ∀ U, ∀ j ≤ K, PowerSeries.coeff j
            (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
              (mapKernel timeDeriv (timeKernel κ fun _ => m))) x U) =
          PowerSeries.coeff j
            (collapseField (markedKernel V (G.boundaryData (η r)) lam oN K)
                (truncatedOperator (G.boundaryData (η r)) V hA oN K x) U -
              truncatedOperator (G.boundaryData (η r)) V hA oN K
                (collapseField (markedKernel V (G.boundaryData (η r)) lam oN K) x) U)) :
    ∃ (Z : (List ((G.boundaryData G.eta).variables ι).Point →
          PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
        (List ((G.boundaryData G.eta).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]))
      (M' : (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
        PowerSeries (LaurentPolynomial ℂ)[X]]
        (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])),
      HasLowerRows Z ∧
      (∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
        Z F ∈ timeFunctionals ι (G.boundaryData G.eta)) ∧
      (∀ (r : ℕ), ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
        ∀ (U : List ((G.boundaryData G.eta).variables ι).Point) (j K : ℕ), j ≤ K →
          PowerSeries.coeff j (timeValue Z (r : LaurentPolynomial ℂ) x U) = PowerSeries.coeff j
            (collapseField (markedKernel V (G.boundaryData (η r)) lam oN K) x U)) ∧
      IsBoundaryConjugation { G with eta := η 0 } (η 1) V oN (pathExponential Z) ∧
      (∀ Ψ ∈ formalFunctionals (G.variables ι) StateRing,
        pathExponential (extendTime G.eta Z) Ψ =
          extendToResidual G (η 1) (pathExponential Z) Ψ) ∧
      HasLowerRows (extendTime G.eta Z) ∧
      (∀ F ∈ timeFunctionals ι G, extendTime G.eta Z F ∈ timeFunctionals ι G) ∧
      (∀ F ∈ timeFunctionals ι G, HasDegree (-1) F → HasDegree (-1) (extendTime G.eta Z F)) ∧
      (∀ x ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G x →
        timeDeriv ∘ M' (constTime ∘ x) = extendTime G.eta Z (M' (constTime ∘ x)) -
          M' (extendTime G.eta Z (constTime ∘ x))) ∧
      (∀ (r : ℕ), ∀ x ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G x →
        evalTime (r : LaurentPolynomial ℂ) ∘ M' (constTime ∘ x) =
          masterOperator V { G with eta := η r } oN x) ∧
      ∀ (r : ℕ), ∀ x ∈ formalFunctionals (G.variables ι) StateRing,
        ∀ (l : List (G.variables ι).Point) (j K : ℕ), j ≤ K →
          PowerSeries.coeff j (timeValue (extendTime G.eta Z) (r : LaurentPolynomial ℂ) x l) =
            PowerSeries.coeff j (collapseField
              (liftKernel G (markedKernel V (G.boundaryData (η r)) lam oN K)) x l) := by
  obtain ⟨κ', mκ, hκw, hκb, hκnil, hκpoly, hκ⟩ :=
    exists_operatorTimeKernels (V := V) (G := G.boundaryData G.eta) hincl hA he oN
  obtain ⟨τ', mτ, hτw, hτb, hτe, hτval, hτ⟩ :=
    exists_markedTimeKernels (V := V) (G := G.boundaryData G.eta) hn hincl hA he oN hlam hq
  set κ := fun K => timeKernel (κ' K) fun _ => mκ K
  set τ := fun K => timeKernel (τ' K) fun _ => mτ K
  have hval : ∀ (r K : ℕ), ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      ∀ U, listKernelValue (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K) U) g =
        listKernelValue (markedKernel V (G.boundaryData (η r)) lam oN K U) g := fun r K g hg U => by
    rw [hη r]
    exact hτval r K U g hg
  have hcol : ∀ (r K : ℕ), ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      ∀ U, collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K)) x U =
        collapseField (markedKernel V (G.boundaryData (η r)) lam oN K) x U := fun r K x hx U =>
    splitSum_congr fun S T _ => hval r K _ (formalFunctionals_append hx T) S
  have hκ₁ : ∀ (r i : ℕ), ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      ∀ U, PowerSeries.coeff i
          (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (κ i)) x U) =
        PowerSeries.coeff i
          (collapseField (operatorKernel V (G.boundaryData (η r)) oN i) x U) :=
    fun r i x hx U => by
      rw [hη r]
      exact hκ r i x hx U
  have hsymm' : ∀ (r K : ℕ) (g : List ((G.boundaryData G.eta).variables ι).Point → StateRing),
      IsSymmetricFunctional g → IsSymmetricFunctional fun U =>
        listKernelValue (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K) U) g :=
    fun r K g hg => by
      rw [show (fun U => listKernelValue (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K) U) g)
        = fun U => listKernelValue (markedKernel V (G.boundaryData (η r)) lam oN K U) g from
          funext (hval r K g hg.1)]
      exact hsymm r K g hg
  have hkeep : ∀ r : ℕ, ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      IsWordSymmetric (G.boundaryData G.eta) x →
      boundaryOperator V (G.boundaryData (η r)) oN x ∈
          formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing ∧
        timeValue (fieldFamily τ) (r : LaurentPolynomial ℂ) x ∈
          formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing :=
    fun r x hx hw => ⟨(hΩ r x ⟨hx, hw⟩).1,
      (isSymmetricFunctional_timeValue_fieldFamily (hτ r) (hsymm' r) ⟨hx, hw⟩).1⟩
  have hcomm' : ∀ (r K : ℕ), ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      IsWordSymmetric (G.boundaryData G.eta) x → ∀ U, ∀ j ≤ K, PowerSeries.coeff j
          (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
            (mapKernel timeDeriv (κ K))) x U) =
        PowerSeries.coeff j
          (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K))
              (truncatedOperator (G.boundaryData (η r)) V hA oN K x) U -
            truncatedOperator (G.boundaryData (η r)) V hA oN K
              (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K)) x) U) :=
    fun r K x hx hw U j hj => by
      have hfun : collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K)) x =
          collapseField (markedKernel V (G.boundaryData (η r)) lam oN K) x := funext (hcol r K x hx)
      have hag : ∀ U', AgreeUpTo K (truncatedOperator (G.boundaryData (η r)) V hA oN K x U')
          (boundaryOperator V (G.boundaryData (η r)) oN x U') := fun U' i hi =>
        (agreeUpTo_boundaryOperator (G.boundaryData (η r)) hA V hn oN K x U' i hi).symm
      have hT : PowerSeries.coeff j (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
          (τ K)) (truncatedOperator (G.boundaryData (η r)) V hA oN K x) U) =
          PowerSeries.coeff j (collapseField (markedKernel V (G.boundaryData (η r)) lam oN K)
            (truncatedOperator (G.boundaryData (η r)) V hA oN K x) U) :=
        ((AgreeUpTo.collapseField _ hag U j hj).trans
          (congrArg (PowerSeries.coeff j) (hcol r K _ (hΩ r x ⟨hx, hw⟩).1 U))).trans
            (AgreeUpTo.collapseField _ hag U j hj).symm
      refine (hcomm K (mκ K) (κ' K) (hκw K) (hκnil K) (hκpoly K) r x hx hw U j hj).trans ?_
      rw [map_sub, map_sub, hT]
      exact congrArg (fun f => _ - PowerSeries.coeff j
        (truncatedOperator (G.boundaryData (η r)) V hA oN K f U)) hfun.symm
  have hτ0 : ∀ i S, ∀ c ∈ τ i S, PowerSeries.constantCoeff c.1 = 0 := fun i S c hc =>
    constantCoeff_timeKernel (τ' i) (fun _ => mτ i) (fun i' S' c' hc' =>
      (PowerSeries.coeff_zero_eq_constantCoeff_apply c'.1).symm.trans
        (hτb i i' S' c' hc' 0 (Or.inl rfl))) hc
  have hlow : HasLowerRows (fieldFamily τ) := hasLowerRows_fieldFamily hτ0
  have hmap : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      fieldFamily τ F ∈ timeFunctionals ι (G.boundaryData G.eta) := fun F hF =>
    mem_timeFunctionals_of_evalTime fun r => by
      have h := evalTime_mem hF (r : LaurentPolynomial ℂ)
      rw [← timeValue_evalTime]
      exact isSymmetricFunctional_timeValue_fieldFamily (hτ r) (hsymm' r) ⟨h.1, h.2⟩
  have heven : ∀ (r K : ℕ), ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      IsEvenKernel (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K)) g :=
    fun r K g hg => isEvenKernel_timeKernel_natCast (fun i => hτe K i g hg) r
  have hdeg : ∀ d, ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta), HasDegree d F →
      HasDegree d (fieldFamily τ F) := fun d F hF hd => hasDegree_of_evalTime fun r l hl => by
    have h := evalTime_mem hF (r : LaurentPolynomial ℂ)
    rw [← timeValue_evalTime]
    refine PowerSeries.ext fun j => ?_
    rw [coeff_timeValue_fieldFamily (hτ r) h.1 le_rfl, hasDegree_collapseField_of_even
      (heven r j _ h.1) (fun l hl => (congrArg _ (hd l hl)).trans (map_zero _)) l hl]
  have hext : ∀ F ∈ timeFunctionals ι G, extendTime G.eta (fieldFamily τ) F ∈ timeFunctionals ι G :=
    fun F hF => extendTime_fieldFamily_mem hτ hsymm' hF
  have hextdeg : ∀ F ∈ timeFunctionals ι G, HasDegree (-1) F →
      HasDegree (-1) (extendTime G.eta (fieldFamily τ) F) := fun F hF hd =>
    hasDegree_of_evalTime fun r l hl => by
      have h := evalTime_mem hF (r : LaurentPolynomial ℂ)
      rw [← timeValue_evalTime]
      refine PowerSeries.ext fun j => ?_
      rw [coeff_timeValue_extendTime (hτ r) h.1 le_rfl, hasDegree_collapseField_of_even
        (isEvenKernel_liftKernel (heven r j) h.1)
        (fun l hl => (congrArg _ (hd l hl)).trans (map_zero _)) l hl]
  have hX : ∀ (r : ℕ), ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      evalTime (r : LaurentPolynomial ℂ) ∘ operatorFamily (G.boundaryData G.eta) hA κ F =
        boundaryOperator V (G.boundaryData (η r)) oN (evalTime (r : LaurentPolynomial ℂ) ∘ F) :=
    fun r F hF => by
      rw [← timeValue_evalTime]
      exact timeValue_operatorFamily (G.boundaryData G.eta) hA hn hκ₁ r (evalTime_mem hF _).1
  refine ⟨fieldFamily τ, masterFamily G hA κ, hlow, hmap, fun r x hx U j K hj => ?_, ?_,
    fun Ψ hΨ => ?_, hasLowerRows_extendTime hlow, hext, hextdeg, fun x hx hw => ?_,
    fun r x hx hw => ?_, fun r x hx l j K hj => ?_⟩
  · rw [coeff_timeValue_fieldFamily (hτ r) hx hj, hcol r K x hx U]
  · refine isBoundaryConjugation_pathExponential (G := { G with eta := η 0 })
      (X := operatorFamily (G.boundaryData G.eta) hA κ) V (η 1) oN hlow.constantCoeff_eq_zero hmap
      hdeg (fun F hF => timeDeriv_operatorFamily (G.boundaryData G.eta) hA hn hκ₁ hτ hkeep hcomm'
        hF) ?_ ?_
    · intro F hF
      have h := hX 0 F hF
      rw [Nat.cast_zero] at h
      exact h
    · intro F hF
      have h := hX 1 F hF
      rw [Nat.cast_one] at h
      exact h
  · rw [pathExponential_extendTime hlow.constantCoeff_eq_zero hΨ]
    exact extendToResidual_with_eta (η' := η 1) (pathExponential (fieldFamily τ)) Ψ
  · exact timeDeriv_masterFamily G hA hn hκ₁ hτ hkeep hcomm' hx hw heven
  · rw [← timeValue_masterFamily G hA hn hκ₁ r hx]
    rfl
  · rw [coeff_timeValue_extendTime (hτ r) hx hj]
    refine congrArg (PowerSeries.coeff j) ?_
    refine (collapseField_liftKernel_eq _ hx l).trans
      (Eq.trans ?_ (collapseField_liftKernel_eq _ hx l).symm)
    exact congrArg (_ * ·) (hcol r K _ (mem_formalFunctionals_inclusion_append G hx _) _)

end QuantisationTheory.BVBFV

end
