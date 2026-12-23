/-
The variation of the states along the derivative of a form smooth on the two-point space.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ExactShift
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.Cutoff

/-!
# The variation along `d λ` is exact up to the faces with the mark

For a form `λ` smooth on the two-point space the variation of the states along `d λ` is the limit
of those along `d` of the cut-off forms, which are smooth, plus the faces of the strata containing
the marked edge.  If the cut-off variations are exact, it is exact up to these faces.

## Main definitions

* `QuantisationTheory.BVBFV.markedFaceSum`: the faces with the mark, with the constants of the
  graphs.

## Main results

* `QuantisationTheory.BVBFV.tendsto_configurationIntegral_edgeFormTerm_cutoff`: one graph.
* `QuantisationTheory.BVBFV.tendsto_edgeVariation_cutoff`: the sum over graphs.
* `QuantisationTheory.BVBFV.exists_primitive_edgeVariation_of_isProductLimit`
* `QuantisationTheory.BVBFV.exists_primitive_edgeVariation_sub_markedFaceSum`: **the variation less
  the faces with the mark is exact.**

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Set
open scoped Manifold ContDiff Topology
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

open Classical in
/-- The faces with the mark of the graphs with `K` vertices on a list, with their constants. -/
def markedFaceSum {n q : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
    (G : GaugeData n P.M P.N) (lam : P.PairForm q) (K : ℕ) (l : List (G.variables ι).Point) :
    LaurentPolynomial ℂ :=
  (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial (graphConstant Γ * ∑ i ∈ edgeSlotSet Γ, ∑ T ∈ markStrata Γ i,
        markedFaceValue lam Γ i T) (graphExponent Γ)

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} {V : Interaction (m + 1) P.M ι}
  {G : GaugeData (m + 1) P.M P.N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point} {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
  {i : Fin (graphSlots V G τ l Γ).length} {lam : P.PairForm m}

/-- The graph with a form on one edge, by the factors with the mark. -/
theorem edgeFormTerm_eq_valueList (μ : P.PairForm (m + 1)) {g g' : HalfEdge V G τ l}
    (hget : (graphSlots V G τ l Γ).get i = Sum.inr g) (hg : Γ g = Sum.inl g') (x : Fin k → P.M)
    (y : Fin (boundaryCount G l) → P.N)
    (w : Fin (k * (m + 1 + 1) + boundaryCount G l * (m + 1)) →
      ConfigurationVector (m + 1) k (boundaryCount G l)) :
    edgeFormTerm μ Γ i x y w = (((graphSign Γ : ℤˣ) : ℤ) : ℂ) *
      (wedgeValue (valueList G ((markedFactors lam Γ i).set i
        (PointFactor.pair g.vertex g'.vertex (m + 1) μ)) x y) w : ℂ) := by
  refine congrArg (fun L : List (HomForm (ConfigurationVector (m + 1) k (boundaryCount G l))) =>
    (((graphSign Γ : ℤˣ) : ℤ) : ℂ) * (wedgeValue L w : ℂ)) ?_
  rw [markedFactors_eq hget hg, List.set_set, valueList, List.map_set,
    map_value_graphPointFactors, hget]
  refine congrArg (List.set _ i.1) ?_
  show (⟨_, insertionFormAt (G := G.withForms μ G.chi G.chiDual) x y g (Γ g)⟩ : HomForm _) = _
  rw [hg]
  rcases g with q | q <;> rcases g' with q' | q' <;> rfl

/-- Where two boundary vertices of a factor with the mark meet, a boundary field vanishes
nearby. -/
theorem exists_boundary_mem_markedFactors (hG : IsStokesGaugeData P G) (hΓ : IsGraph V G τ l Γ)
    {g g' : HalfEdge V G τ l} (hget : (graphSlots V G τ l Γ).get i = Sum.inr g)
    (hg : Γ g = Sum.inl g') {j : PointFactor (m + 1) k (boundaryCount G l) P.M P.N}
    (hj : j ∈ markedFactors lam Γ i) {b b' : Fin (boundaryCount G l)}
    (hjp : j.pointPair = some (Sum.inr b, Sum.inr b')) {y : Fin (boundaryCount G l) → P.N}
    (hy : y b = y b') :
    ∃ b₀ q f, PointFactor.boundary b₀ q f ∈ markedFactors lam Γ i ∧
      ∀ᶠ z in 𝓝 (y b₀), f z = 0 := by
  rw [markedFactors_eq hget hg] at hj ⊢
  obtain ⟨h, h', hh, hv, hv'⟩ : ∃ h h', Γ h = Sum.inl h' ∧ h.vertex = Sum.inr b ∧
      h'.vertex = Sum.inr b' := by
    rcases List.mem_or_eq_of_mem_set hj with hm | rfl
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hm
      rcases s with (v | c) | h
      · simp [slotPointFactor, PointFactor.pointPair] at hjp
      · simp [slotPointFactor, PointFactor.pointPair] at hjp
      rcases hh : Γ h with h' | a
      · simp only [slotPointFactor_edge hh, PointFactor.pointPair, Option.some.injEq,
          Prod.mk.injEq] at hjp
        exact ⟨h, h', hh, hjp⟩
      · simp [slotPointFactor, insertionPointFactor, hh, PointFactor.pointPair] at hjp
    · simp only [PointFactor.pointPair, Option.some.injEq, Prod.mk.injEq] at hjp
      exact ⟨g, g', hg, hjp⟩
  rcases h with a | a
  · exact absurd hv Sum.inl_ne_inr
  rcases h' with a' | a'
  · exact absurd hv' Sum.inl_ne_inr
  obtain rfl : a.1 = b := Sum.inr.inj hv
  obtain rfl : a'.1 = b' := Sum.inr.inj hv'
  obtain ⟨b₀, hb₀⟩ := exists_eventually_boundaryFieldForm_eq_zero_of_eq hG.isClopen_aPart
    (hΓ.1 _ _ hh).2.side_ne hy
  obtain ⟨r, hr, he⟩ := List.getElem_of_mem
    (show (Sum.inl (Sum.inr b₀) : GraphSlot V G τ l) ∈ graphSlots V G τ l Γ by simp [graphSlots])
  refine ⟨b₀, _, boundaryFieldForm b₀, List.mem_iff_getElem.2 ⟨r, by simpa [graphPointFactors]
    using hr, ?_⟩, hb₀⟩
  have hne : i.1 ≠ r := fun hir => by
    have : (graphSlots V G τ l Γ).get i = Sum.inl (Sum.inr b₀) := by
      subst hir
      exact he
    exact Sum.inl_ne_inr (this.symm.trans hget)
  simp [graphPointFactors, hne, he, slotPointFactor]

/-- The slots before `i` with the mark. -/
theorem sum_degree_take_markedFactors :
    (((markedFactors lam Γ i).take i).map PointFactor.degree).sum =
      slotDegreeSum Γ ((graphSlots V G τ l Γ).take i) := by
  rw [markedFactors, List.take_set_of_le (le_refl _), graphPointFactors, ← List.map_take,
    List.map_map, slotDegreeSum]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rcases s with (v | b) | h
  · rfl
  · rfl
  · show (insertionPointFactor h (Γ h)).degree = insertionDegree (Γ h)
    cases Γ h <;> rfl

variable {A : Type} [Fintype A] {e : A → P.M → ℝ}
  (he : ∀ a, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞ (e a))
  (hinj : ∀ x x', (∀ a, e a x = e a x') → x = x')
  (hlam : IsSmoothOnTwoPoints P lam)

include he hinj hlam

open Classical in
/-- **One graph**: the graph with `d λ` on an edge is the limit of those with the derivatives of
the cut-off forms plus the faces with the mark. -/
theorem tendsto_configurationIntegral_edgeFormTerm_cutoff (hG : IsStokesGaugeData P G)
    (hΓ : IsGraph V G τ l Γ) (hi : i ∈ edgeSlotSet Γ) :
    Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation
        (edgeFormTerm (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
          (cutoffForm e ε lam)) Γ i))
      (𝓝[>] 0) (𝓝 (configurationIntegral P.orientation P.boundaryOrientation
          (edgeFormTerm (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) Γ i) -
        ∑ T ∈ markStrata Γ i, markedFaceValue lam Γ i T)) := by
  obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hi).2
  set S := markedFactors lam Γ i with hSdef
  have hsum := sum_degree_markedFactors (lam := lam) hi
  have hlen : i.1 < S.length := by simp [hSdef, markedFactors, graphPointFactors]
  set pre := slotDegreeSum Γ ((graphSlots V G τ l Γ).take i)
  set gs : ℂ := (((graphSign Γ : ℤˣ) : ℤ) : ℂ)
  have hterm : ∀ μ : P.PairForm (m + 1), configurationIntegral P.orientation P.boundaryOrientation
      (edgeFormTerm μ Γ i) = gs * (-1) ^ pre *
        configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
          (-1 : ℂ) ^ ((S.take i).map PointFactor.degree).sum *
            (wedgeValue (valueList G (S.set i
              (PointFactor.pair g.vertex g'.vertex (m + 1) μ)) x y) w : ℂ) := fun μ => by
    rw [← configurationIntegral_mul_left]
    refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
    rw [edgeFormTerm_eq_valueList (lam := lam) μ hget hg, hSdef, sum_degree_take_markedFactors,
      mul_assoc, ← mul_assoc ((-1 : ℂ) ^ pre), ← mul_pow]
    simp [gs]
  by_cases hdeg : (S.map PointFactor.degree).sum + 1 =
      k * (m + 1 + 1) + boundaryCount G l * (m + 1)
  swap
  · have hzero : ∀ μ : P.PairForm (m + 1), configurationIntegral P.orientation
        P.boundaryOrientation (edgeFormTerm μ Γ i) = 0 := fun μ => by
      have hF : edgeFormTerm μ Γ i = fun _ _ _ => 0 := by
        funext x y w
        rw [edgeFormTerm_eq_valueList (lam := lam) μ hget hg, wedgeValue_of_degreeSum_ne,
          Complex.ofReal_zero, mul_zero]
        rw [valueList, degreeSum_map]
        refine fun h => hdeg (Eq.trans ?_ h)
        rw [markedFactors_eq hget hg] at hSdef
        rw [markedFactors_eq hget hg, hSdef, List.set_set, List.set_eq_take_append_cons_drop,
          List.set_eq_take_append_cons_drop, if_pos (by simp [graphPointFactors]),
          if_pos (by simp [graphPointFactors])]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          PointFactor.degree]
        omega
      rw [hF]
      simp [configurationIntegral, configurationIntegrand]
    simp only [hzero]
    rw [Finset.sum_eq_zero fun T _ => by
      rw [markedFaceValue, stratumFace_of_degree_ne hdeg T, mul_zero], sub_zero]
    exact tendsto_const_nhds
  have hgetS : S.get ⟨i, hlen⟩ = PointFactor.pair g.vertex g'.vertex m lam := by
    simp [hSdef, markedFactors_eq hget hg]
  have h := tendsto_integral_cutoffFactor e he hinj (fun h => absurd h (Nat.succ_ne_zero m))
    hG.incl_eq hG.smooth_eta (isRegular_markedFactors hG hΓ hi hlam) hdeg
    (fun j hj b b' hjp y hy => exists_boundary_mem_markedFactors hG hΓ hget hg hj hjp hy) hgetS
  have hmark : markStrata Γ i = Finset.univ.filter fun T =>
      g.vertex ∈ stratumMembers T ∧ g'.vertex ∈ stratumMembers T :=
    Finset.ext fun T => by simp [mem_markStrata_iff hget hg T]
  refine ((h.const_mul (gs * (-1) ^ pre)).congr fun ε => (hterm _).symm).trans
    (le_of_eq (congrArg 𝓝 ?_))
  rw [hterm, mul_sub, hmark, Finset.mul_sum]
  refine congrArg₂ (· - ·) (congrArg (gs * (-1) ^ pre * ·) (congrArg _
    (funext fun x => funext fun y => funext fun w => ?_))) (Finset.sum_congr rfl fun T _ => rfl)
  rw [differentiatedTerm, hgetS]
  rfl

open Classical in
/-- **The sum over the graphs**: the variation along `d λ` is the limit of those along the
derivatives of the cut-off forms plus the faces with the mark. -/
theorem tendsto_edgeVariation_cutoff (hG : IsStokesGaugeData P G) (K : ℕ) (c : ℤ)
    (l : List (G.variables ι).Point) :
    Tendsto (fun N : ℕ => (edgeVariation V G (Manifold.extDeriv
        ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
          (cutoffForm e ((N : ℝ) + 1)⁻¹ lam)) K l).coeff c) atTop
      (𝓝 ((edgeVariation V G (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam)
        K l).coeff c - (markedFaceSum V G lam K l).coeff c)) := by
  have hcoeff : ∀ F : ∀ τ : Fin K → V.Monomial,
      (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → ℂ,
      ((K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
          hbarMonomial (graphConstant Γ * F τ Γ) (graphExponent Γ)).coeff c =
      (K.factorial : ℂ)⁻¹ * ∑ τ : Fin K → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
          graphConstant Γ * F τ Γ * (hbarMonomial 1 (graphExponent Γ)).coeff c := fun F => by
    simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Γ _ => ?_)
    conv_lhs => rw [← mul_one (graphConstant Γ * _), ← smul_hbarMonomial]
    rfl
  simp only [edgeVariation, markedFaceSum, hcoeff, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  refine (tendsto_finsetSum _ fun τ _ => tendsto_finsetSum _ fun Γ hΓ =>
    (((tendsto_finsetSum _ fun i hi => ?_).const_mul _).mul_const _)).const_mul _
  refine (tendsto_configurationIntegral_edgeFormTerm_cutoff he hinj hlam hG
    (Finset.mem_filter.1 hΓ).2 hi).comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun N => ?_⟩)
  · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  · exact mem_Ioi.2 (by positivity)

omit he hinj hlam

omit [Fintype A] in
/-- **The variation along a limit of differentials of products is exact**, in the window. -/
theorem exists_primitive_edgeVariation_of_isProductLimit [Fintype ι] [DecidableEq ι]
    (W : ResidualSpace P) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V W.gaugeData) {μ : P.PairForm (m + 1)}
    (hμ : IsSmoothOnTwoPoints P μ) (hlimit : IsProductLimit μ) :
    ∃ ξ : List (W.gaugeData.variables ι).Point → StateRing,
      ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (edgeWindow V W.gaugeData) ξ ∧
        ∀ l K e, seriesCoefficient K e (masterOperator V W.gaugeData P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ξ l) =
          (edgeVariation V W.gaugeData μ K l).coeff e := by
  obtain ⟨J, _, θ, hθ, happ⟩ := hlimit
  choose S hS pa pb hpq a b c ha hb ha0 hb0 hc hcb heq using fun N : ℕ =>
    happ ((N : ℝ) + 1)⁻¹ (by positivity)
  have hlim : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact exists_primitive_edgeVariation_of_tendsto (V := V) W (Nat.succ_ne_zero m) hμ hθ heq hc hcb
    hlim fun N => exists_primitive_edgeVariation_pair W (hpq N) (Nat.succ_ne_zero m) hcme hV
      hhidden (ha N) (hb N) (ha0 N) (hb0 N)

include he hinj hlam

/-- **The variation along `d λ` less the faces with the mark is exact**, if the derivatives of
the cut-off forms are limits of differentials of products. -/
theorem exists_primitive_edgeVariation_sub_markedFaceSum [Fintype ι] [DecidableEq ι]
    (W : ResidualSpace P) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V W.gaugeData)
    (hlimit : ∀ ε, IsProductLimit
      (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (cutoffForm e ε lam))) :
    ∃ ξ : List (W.gaugeData.variables ι).Point → StateRing,
      ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (edgeWindow V W.gaugeData) ξ ∧
        ∀ l K c, seriesCoefficient K c (masterOperator V W.gaugeData P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ξ l) =
          (edgeVariation V W.gaugeData
              (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) K l).coeff c -
            (markedFaceSum V W.gaugeData lam K l).coeff c := by
  have hG : IsStokesGaugeData P W.gaugeData := isStokesGaugeData W
  choose ξ h₁ h₂ h₃ h₄ h₅ using fun N : ℕ =>
    exists_primitive_edgeVariation_of_isProductLimit W hcme hV hhidden
      (isSmoothOnTwoPoints_of_isSmoothForm
        (isSmoothForm_cutoffForm e he ((N : ℝ) + 1)⁻¹ hlam).extDeriv) (hlimit _)
  obtain ⟨ζ, g₁, g₂, g₃, g₄, g₅⟩ := exists_primitive_of_tendsto V W.gaugeData
    P.boundaryOrientation (Nat.succ_ne_zero m)
    (R := fun l F => constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
      derivation (residualDifferential W ι) F l)
    (fun l => (isFiniteLinear_derivation _ l).constMul _) (edgeWindow V W.gaugeData) (f := atTop)
    (ξ := ξ) (fun N => ⟨h₁ N, h₂ N, h₃ N, h₄ N⟩)
    (y := fun l => PowerSeries.mk fun K => edgeVariation V W.gaugeData
        (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) K l -
      markedFaceSum V W.gaugeData lam K l) fun l K c => by
      refine Tendsto.congr (fun N => (h₅ N l K c).symm) ?_
      rw [seriesCoefficient, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      exact tendsto_edgeVariation_cutoff he hinj hlam hG K c l
  exact ⟨ζ, g₁, g₂, g₃, g₄, fun l K c => by
    rw [g₅ l, seriesCoefficient, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply]⟩

end QuantisationTheory.BVBFV
