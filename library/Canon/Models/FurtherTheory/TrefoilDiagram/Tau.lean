/-
The τ-invariant of the right-handed trefoil on a diagram of genus one.
-/
import Canon.KnotFloer.Tau
import Canon.Lemmas.Filtration.NonzeroLevel
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Models.FurtherTheory.TrefoilDiagram.Complex
import Canon.Models.FurtherTheory.TrefoilDiagram.Count
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The τ-invariant of the trefoil

On the two waves, for a generic path, the least level of the hat complex is `1`.  So the knot of the
diagram, which is isotopic to the torus knot of type `(3, 2)`, has `τ = 1`: this fixes the
handedness in the conventions of `KnotFloer.IsTau`.

## Main results

* `FurtherTheory.TrefoilDiagram.ofPath_iff`: the value on the diagram.
* `FurtherTheory.TrefoilDiagram.holdsForGenericPath_ofPath_iff`: for every triple it is the
  generic value, and the only one.
* `FurtherTheory.TrefoilDiagram.isTau_knot`: the knot of the diagram, isotopic to the torus knot
  of type `(3, 2)`, has `τ = 1`.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

/-- An element is a multiple of `U` when its constant coefficients vanish. -/
theorem mem_uMultiples_iff (c : Gen →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    c ∈ KnotFloer.IsTau.uMultiples Gen ↔ ∀ x, MvPolynomial.constantCoeff (c x) = 0 := by
  classical
  constructor
  · rintro ⟨e, rfl⟩ x
    simp
  · intro h
    have hdvd : ∀ x, ∃ q, c x = MvPolynomial.X 0 * q := fun x => by
      refine (MvPolynomial.X_dvd_iff_modMonomial_eq_zero (i := (0 : Fin 1))).2 ?_
      ext m
      rw [MvPolynomial.coeff_zero]
      by_cases hm : Finsupp.single (0 : Fin 1) 1 ≤ m
      · exact MvPolynomial.coeff_modMonomial_of_le _ hm
      · rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm]
        have h0 : m = 0 := Finsupp.ext fun t => by
          rw [Subsingleton.elim t 0]
          rw [Finsupp.single_le_iff] at hm
          simpa using hm
        subst h0
        exact h x
    choose q hq using hdvd
    refine ⟨Finsupp.equivFunOnFinite.symm q, Finsupp.ext fun x => ?_⟩
    simp [hq]

/-- An element of a level has no constant coefficient at a generator of a higher grading. -/
theorem constantCoeff_eq_zero_of_mem_level {A : Gen → Fin 1 → ℚ} {k : ℚ}
    {c : Gen →₀ MvPolynomial (Fin 1) (ZMod 2)} (hc : c ∈ alexanderLevel id A fun _ => k)
    {x : Gen} (hx : k < A x 0) : MvPolynomial.constantCoeff (c x) = 0 := by
  classical
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨y, m, hm, rfl⟩ := hc
    rw [Finsupp.single_apply]
    split_ifs with hyx
    · subst hyx
      rw [MvPolynomial.constantCoeff_monomial, if_neg]
      rintro rfl
      have := hm 0
      simp at this
      linarith
    · exact map_zero _
  | zero => simp
  | add c d _ _ hc hd => simp [hc, hd]
  | smul p c _ hc => simp [hc]

variable {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}

/-- The first crossing is a cycle of level one and no boundary; every cycle of lower level is a
boundary. -/
theorem isLeastLevel_one (hJ : IsOddPath J) :
    KnotFloer.IsTau.IsLeastLevel (delta J) alexander 1 := by
  classical
  refine ⟨(FilteredComplex.inducedFiltration_mapQ_ne_bot_iff (KnotFloer.IsTau.uMultiples Gen)
    (delta J) _ (fun m : ℤ => alexanderLevel id alexander fun _ => (m : ℚ)) 1).2
    ⟨Finsupp.single (gen 0) 1, ?_, ?_, fun e he => ?_⟩, fun k hk => ?_⟩
  · refine Submodule.subset_span ⟨gen 0, 0, fun t => by simp [alexander], ?_⟩
    rw [MvPolynomial.monomial_zero', map_one]
  · rw [delta_single_first J]
    exact zero_mem _
  · have h := (mem_uMultiples_iff _).1 he (gen 0)
    rw [Finsupp.sub_apply, map_sub, constantCoeff_minus_apply hJ] at h
    simp at h
  · by_contra hlt
    obtain ⟨c, hc, hdc, hne⟩ := (FilteredComplex.inducedFiltration_mapQ_ne_bot_iff
      (KnotFloer.IsTau.uMultiples Gen) (delta J) _
      (fun m : ℤ => alexanderLevel id alexander fun _ => (m : ℚ)) k).1 hk
    have h0 : MvPolynomial.constantCoeff (c (gen 0)) = 0 := by
      refine constantCoeff_eq_zero_of_mem_level hc ?_
      have : (k : ℚ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
      simp only [alexander, genIndex_gen]
      simp
      linarith
    have h1 : MvPolynomial.constantCoeff (c (gen 1)) = 0 := by
      have h := (mem_uMultiples_iff _).1 hdc (gen 2)
      rwa [constantCoeff_minus_apply hJ, if_pos rfl] at h
    refine hne (Finsupp.single (gen 1) (MvPolynomial.C (MvPolynomial.constantCoeff (c (gen 2)))))
      ((mem_uMultiples_iff _).2 fun x => ?_)
    obtain ⟨i, rfl⟩ := gen_bijective.2 x
    rw [Finsupp.sub_apply, map_sub, constantCoeff_minus_apply hJ, Finsupp.single_eq_same]
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simp

/-- **The value on the diagram is one, and no other.** -/
theorem ofPath_iff (hJ : IsOddPath J) (n : ℤ) :
    KnotFloer.IsTau.OfPath (range ∘ lowerCurve) (range ∘ upperCurve) wPoint zPoint J n ↔
      n = 1 := by
  refine ⟨fun ⟨M, A, hgr, hn⟩ => ?_, fun h => h ▸ ⟨_, _, isGrading hJ, isLeastLevel_one hJ⟩⟩
  rw [eq_alexander_of_isGrading J hgr] at hn
  exact IsLeast.unique hn (isLeastLevel_one hJ)

section Choices

variable {B : Set AngleTorus} {V : Set (SymmetricProductSpace AngleTorus 1)}
  {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
  (hB : MeetsEveryRegion (range ∘ lowerCurve) (range ∘ upperCurve) B)
  (hV : Disjoint (closure V) (torus (range ∘ lowerCurve) ∪ torus (range ∘ upperCurve)))
  (hT : ∃ J, IsNearlySymmetric (range ∘ lowerCurve) (range ∘ upperCurve) B V η J)

include hB in
/-- A marked set that meets every region has a point in the region of the first basepoint. -/
theorem exists_mem_component_wPoint : ∃ b ∈ B,
    b ∈ connectedComponentIn (offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) wPoint := by
  have hw := mem_offCurves_of_mem_markedPoints (q := wPoint) (Or.inl rfl)
  rw [offCurves_eq] at hw ⊢
  exact hB wPoint hw

include hB hV hT in
/-- The given data as analytic data of the waves with a marked point of the region of `w` as
basepoint. -/
theorem exists_analyticData_of_triple : ∃ (b : AngleTorus)
    (hb : b ∈ connectedComponentIn (offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) wPoint)
    (A : AnalyticData (diagramAt b (connectedComponentIn_subset _ _ hb))),
    A.marked = B ∧ A.nearDiagonal = V ∧ A.metric = η := by
  obtain ⟨b, hbB, hb⟩ := exists_mem_component_wPoint hB
  exact ⟨b, hb, { marked := B
                  nearDiagonal := V
                  metric := η
                  isData := hT.elim fun _ h => h.1
                  meetsEveryRegion := hB
                  w_mem := fun _ => hbB
                  disjoint_closure := hV }, rfl, rfl, rfl⟩

include hB hV in
/-- **For every triple and a generic path the value on the diagram is one, and no other.** -/
theorem holdsForGenericPath_ofPath_of_triple :
    HoldsForGenericPath hT fun J => ∀ n,
      KnotFloer.IsTau.OfPath (range ∘ lowerCurve) (range ∘ upperCurve) wPoint zPoint J n ↔
        n = 1 := by
  obtain ⟨b, hb, A, rfl, rfl, rfl⟩ := exists_analyticData_of_triple hB hV hT
  obtain ⟨G, hG, hd, hP⟩ := holdsForGenericPath_odd_lensClass hb A
  exact ⟨G, hG, hd, fun J hJ => ofPath_iff (hP J hJ).2⟩

include hB hV in
/-- **The choices of the triple are harmless on this diagram**: a generic path has the value one
and no other. -/
theorem holdsForGenericPath_ofPath_iff (n : ℤ) :
    HoldsForGenericPath hT (fun J =>
      KnotFloer.IsTau.OfPath (range ∘ lowerCurve) (range ∘ upperCurve) wPoint zPoint J n) ↔
      n = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨b, hb, A, rfl, rfl, rfl⟩ := exists_analyticData_of_triple hB hV hT
    obtain ⟨J, hJ, hn⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath
      (holdsForGenericPath_ofPath_of_triple hB hV hT) h
    exact (hJ n).1 hn
  · rintro rfl
    obtain ⟨G, hG, hd, hP⟩ := holdsForGenericPath_ofPath_of_triple hB hV hT
    exact ⟨G, hG, hd, fun J hJ => (hP J hJ 1).2 rfl⟩

end Choices

/-- **The knot of the diagram has `τ = 1`.** -/
theorem isTau_knot : KnotFloer.IsTau Manifold3.TrefoilDiagram.knot 1 := by
  obtain ⟨A, -⟩ := exists_analyticData
  exact ⟨AngleTorus, inferInstance, inferInstance, GenusOneDiagrams.riemannSurface_angleTorus,
    diagram.nonemptySurface, 1, range ∘ lowerCurve, range ∘ upperCurve, wPoint, zPoint, A.marked,
    A.nearDiagonal, A.metric, isDiagramOf, A.meetsEveryRegion, A.disjoint_closure,
    A.exists_isNearlySymmetric,
    (holdsForGenericPath_ofPath_iff A.meetsEveryRegion A.disjoint_closure
      A.exists_isNearlySymmetric 1).2 rfl⟩

end FurtherTheory.TrefoilDiagram
