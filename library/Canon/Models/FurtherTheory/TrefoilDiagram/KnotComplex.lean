/-
The knot-filtered complex of the trefoil on its diagram of genus one.
-/
import Canon.Alexander.NormalizedPolynomial.Sanity
import Canon.Knot.ConnectedSum.Witnesses.AlexanderPolynomial
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.KnotFloer.SurgeryFormula.AnalyticOfData
import Canon.Models.FurtherTheory.TrefoilDiagram.Complex
import Canon.Models.FurtherTheory.TrefoilDiagram.KnotData
import Canon.Models.FurtherTheory.TrefoilDiagram.PointedCount

/-!
# The knot-filtered complex of the trefoil

For a generic path the two lenses of the diagram of the right-handed trefoil both count once.  So
its knot-filtered complex has the three generators `a`, `b`, `c` in the Maslov gradings `0, -1, -2`
and the Alexander gradings `1, 0, -1`, and the differential sends `b` to `U a + c`.

## Main definitions

* `FurtherTheory.TrefoilDiagram.analyticDiagram`: the diagram with analytic data.
* `FurtherTheory.TrefoilDiagram.IsRegularPath`: the paths with regular discs and odd counts.

## Main results

* `FurtherTheory.TrefoilDiagram.holdsForGenericPath_isRegularPath`: a generic path is regular.
* `FurtherTheory.TrefoilDiagram.delta_single`: the differential.
* `FurtherTheory.TrefoilDiagram.isKnotFilteredComplex_iff`: the complex.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff LaurentPolynomial ENNReal

/-- Data for nearly symmetric structures with the three marked points. -/
def analyticData : AnalyticData diagram :=
  exists_analyticData.choose

/-- The marked points of the data. -/
theorem analyticData_marked : analyticData.marked = markedPoints :=
  exists_analyticData.choose_spec

/-- **The diagram with analytic data**: two waves on the torus and the first basepoint, as a diagram
of the three-sphere. -/
def analyticDiagram : AnalyticDiagram (Manifold.sphereOrientation 3) :=
  KnotFloer.SurgeryFormula.analyticDiagramOfData (lower := lowerCurve) (upper := upperCurve)
    (w := wPoint) (ι := embedding)
    (by rw [← funext fun i => Matrix.cons_val_fin_one (embedding wPoint) ![] i]
        exact isComplexHeegaardDiagram)
    (fun _ _ hu hv huv _ => TorusSphereMaps.sphere_eq_const hu hv huv)
    analyticData.exists_isNearlySymmetric analyticData.meetsEveryRegion (analyticData.w_mem 0)
    analyticData.disjoint_closure

/-- For a generic path the moduli spaces of index one are cut out transversally. -/
theorem holdsForGenericPath_hasTransverseModuli {D : PointedDiagram} (A : AnalyticData D) :
    A.HoldsForGenericPath (IsKnotFilteredComplex.HasTransverseModuli SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  refine FloerCount.holdsForGenericPath_regularDiscs A hp hp'
    (TR.hasDiscIndex_of_smooth hp hp' (FloerCount.hasSmoothDiscs A))
    fun J hreg x y φ hμ u hu => ?_
  obtain ⟨hJ, hw, hφ, hol⟩ := hu
  have hne := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    x.2 (μ := 1) hμ one_ne_zero hw hφ
  obtain ⟨hsm, hends⟩ := FloerCount.hasSmoothDiscs A x y J u ⟨hw, hol⟩
  subst hφ
  exact Transverse.exists_transverse_stripRep hp hp' hJ hw hol hsm hends
    (hreg x y u ⟨hw, hol⟩ hne) fun h => TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J

variable (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
  TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)

/-- A path of almost complex structures that cuts out the moduli spaces of index one transversally
and counts both lenses oddly. -/
structure IsRegularPath : Prop where
  isPath : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) J
  transverse : IsKnotFilteredComplex.HasTransverseModuli SymmetricProductSpace.mk
    (range ∘ lowerCurve) (range ∘ upperCurve) J
  odd_free : Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ lowerCurve))
    (torus (range ∘ upperCurve)) (gen 1).1 (gen 2).1 freeClass).ncard
  odd_pointed : Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ lowerCurve))
    (torus (range ∘ upperCurve)) (gen 1).1 (gen 0).1 pointedClass).ncard

/-- **A generic path is regular.** -/
theorem holdsForGenericPath_isRegularPath :
    analyticDiagram.HoldsForGenericPath IsRegularPath := by
  have hd : 0 < analyticDiagram.genus + 1 - 1 := Nat.one_pos
  let A := AnalyticBridge.data analyticDiagram hd
  have hz := mem_offCurves_of_mem_markedPoints (q := zPoint) (Or.inr (Or.inl rfl))
  let A' : AnalyticData (diagramAt zPoint hz) :=
    { marked := analyticDiagram.marked
      nearDiagonal := analyticDiagram.nearDiagonal
      metric := analyticDiagram.metric
      isData := analyticDiagram.exists_isNearlySymmetric.elim fun _ h => h.1
      meetsEveryRegion := analyticDiagram.meetsEveryRegion
      disjoint_closure := analyticDiagram.disjoint_closure
      w_mem := fun _ => show zPoint ∈ analyticData.marked from
        analyticData_marked.symm ▸ Or.inr (Or.inl rfl) }
  have hb : wPoint ∈ connectedComponentIn
      (offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) wPoint :=
    mem_connectedComponentIn (mem_offCurves_of_mem_markedPoints (Or.inl rfl))
  have hP : analyticDiagram.HoldsForGenericPath fun J =>
      IsAlmostComplexPath 𝓘(ℝ, Fin (analyticDiagram.genus + 1 - 1) → ℂ) J :=
    ⟨univ, isOpen_univ, mem_univ _, univ, IsGδ.univ, dense_univ, fun J _ => J.2.1.1⟩
  have hT := AnalyticBridge.holdsForGenericPath_and_data hd hP
    (holdsForGenericPath_hasTransverseModuli A)
  obtain ⟨U, hU, hU0, G, hG, hGd, h⟩ := AnalyticBridge.holdsForGenericPath_and_data hd
    (AnalyticBridge.holdsForGenericPath_and_data hd hT (holdsForGenericPath_odd_lensClass hb A))
    (holdsForGenericPath_odd_pointedClass A')
  exact ⟨U, hU, hU0, G, hG, hGd, fun J hJ =>
    ⟨(h J hJ).1.1.1, (h J hJ).1.1.2, (h J hJ).1.2.2, (h J hJ).2.2⟩⟩

variable {J}

/-- A class of index one with an odd number of discs counts once. -/
theorem diskCount_eq_one {i j : Fin 3} {φ : WhitneyClass (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen i).1 (gen j).1}
    (hodd : Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen i).1 (gen j).1 φ).ncard)
    (hμ : height i - height j = 1) {P : WhitneyClass (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen i).1 (gen j).1 → Prop} (hP : P φ) :
    diskCount SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve) J
      (gen i).1 (gen j).1 P = 1 := by
  have := subsingleton_whitneyClass i j
  refine (finsum_eq_single _ φ fun ψ hψ => absurd (Subsingleton.elim ψ _) hψ).trans ?_
  rw [if_pos ⟨(isMaslovIndex_iff _ 1).2 hμ.symm, hP⟩]
  exact (ZMod.natCast_mod _ 2).symm.trans
    ((congrArg (fun m : ℕ => (m : ZMod 2)) (Nat.odd_iff.1 hodd)).trans Nat.cast_one)

/-- A coefficient of the differential. -/
theorem delta_apply (hJ : IsRegularPath J) (i j : Fin 3) :
    delta J (Finsupp.single (gen i) 1) (gen j) =
      if i = 1 ∧ j = 0 then MvPolynomial.X 0 else if i = 1 ∧ j = 2 then 1 else 0 := by
  classical
  have key : ∀ (φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
      (gen i).1 (gen j).1), Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J
        (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) (gen i).1 (gen j).1 φ).ncard →
      height i - height j = 1 → ∀ k : ℕ, (![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i = k →
        delta J (Finsupp.single (gen i) 1) (gen j) = MvPolynomial.X 0 ^ k := by
    intro φ hodd hμ k hk
    rw [delta_single_apply, finsum_eq_single _ (Finsupp.single (0 : Fin 1) k) fun m hm => ?_,
      MvPolynomial.X_pow_eq_monomial]
    · refine congrArg _ (diskCount_eq_one hodd hμ
        ⟨fun μ h => ((isMaslovIndex_iff _ μ).1 h).trans hμ, fun _ n => ?_⟩)
      rw [multiplicity_wPoint_iff, hk, Finsupp.single_eq_same]
    · rw [diskCount_eq_zero J (Or.inr fun h => hm (Finsupp.ext fun t => ?_)), map_zero]
      rw [Subsingleton.elim t 0, Finsupp.single_eq_same]
      exact_mod_cast (hk.symm.trans h).symm
  split_ifs with h h'
  · obtain ⟨rfl, rfl⟩ := h
    simpa using key _ hJ.odd_pointed (by simp [height]) 1 (by simp)
  · obtain ⟨rfl, rfl⟩ := h'
    simpa using key _ hJ.odd_free (by simp [height]) 0 (by simp)
  · rw [delta_single_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    rw [diskCount_eq_zero J (Or.inl ?_), map_zero]
    revert h h'
    fin_cases i <;> fin_cases j <;> simp [height]

/-- **The differential**: it sends the middle crossing to the last one plus `U` times the first. -/
theorem delta_single (hJ : IsRegularPath J) (i : Fin 3) : delta J (Finsupp.single (gen i) 1) =
    (![0, Finsupp.single (gen 0) (MvPolynomial.X 0) + Finsupp.single (gen 2) 1, 0] :
      Fin 3 → Gen →₀ MvPolynomial (Fin 1) (ZMod 2)) i := by
  classical
  refine Finsupp.ext fun y => ?_
  obtain ⟨j, rfl⟩ := gen_bijective.2 y
  rw [delta_apply hJ]
  fin_cases i <;> fin_cases j <;> simp [gen_bijective.1.eq_iff]

/-- The hat differential: it sends the middle crossing to the last one. -/
def hat : (Gen →₀ ZMod 2) →ₗ[ZMod 2] (Gen →₀ ZMod 2) :=
  Finsupp.lsingle (gen 2) ∘ₗ Finsupp.lapply (gen 1)

/-- It is the differential of the hat complex. -/
theorem hatDifferential_eq (hJ : IsRegularPath J) :
    IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (range ∘ lowerCurve)
      (range ∘ upperCurve) wPoint J = hat := by
  classical
  have hcount : ∀ i j, diskCount SymmetricProductSpace.mk (range ∘ lowerCurve)
      (range ∘ upperCurve) J (gen i).1 (gen j).1 (fun φ => HasClassMultiplicity
        SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve) wPoint φ 0) =
      if i = 1 ∧ j = 2 then 1 else 0 := fun i j => by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact diskCount_eq_one hJ.odd_free (by simp [height])
        ((multiplicity_wPoint_iff _ 0).2 (by simp))
    · refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_
      rintro ⟨hμ, hw⟩
      have h1 := (isMaslovIndex_iff φ 1).1 hμ
      have h2 := (multiplicity_wPoint_iff φ 0).1 hw
      revert h h1 h2
      fin_cases i <;> fin_cases j <;> simp [height]
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨i, rfl⟩ := gen_bijective.2 x
  refine (Finsupp.linearCombination_single _ (1 : ZMod 2) (gen i)).trans ((one_smul _ _).trans ?_)
  refine (finsum_eq_single _ (gen 2) fun y hy => ?_).trans ?_
  · obtain ⟨j, rfl⟩ := gen_bijective.2 y
    exact Finsupp.single_eq_zero.2 ((hcount i j).trans (if_neg fun h => hy (by rw [h.2])))
  · refine (congrArg (Finsupp.single (gen 2)) (hcount i 2)).trans ?_
    show _ = Finsupp.single (gen 2) (Finsupp.single (gen i) (1 : ZMod 2) (gen 1))
    rw [Finsupp.single_apply]
    simp [gen_bijective.1.eq_iff]

/-- The homology of the hat complex is spanned by the first crossing. -/
theorem isSphereHomology_hat_iff {M : Gen → ℤ} :
    IsKnotFilteredComplex.IsSphereHomology hat M ↔ M (gen 0) = 0 := by
  have hval : ∀ v : Gen →₀ ZMod 2, hat v = Finsupp.single (gen 2) (v (gen 1)) := fun _ => rfl
  have hne : ∀ i, i ≠ 2 → gen i ≠ gen 2 := fun i hi h => hi (gen_bijective.1 h)
  have hrange : ∀ v : Gen →₀ ZMod 2, v (gen 0) = 0 → hat v = 0 → v ∈ LinearMap.range hat := by
    intro v h0 h1
    rw [hval, Finsupp.single_eq_zero] at h1
    refine ⟨Finsupp.single (gen 1) (v (gen 2)), Finsupp.ext fun x => ?_⟩
    obtain ⟨i, rfl⟩ := gen_bijective.2 x
    rw [hval, Finsupp.single_eq_same]
    fin_cases i
    · exact (Finsupp.single_eq_of_ne (hne 0 (by decide))).trans h0.symm
    · exact (Finsupp.single_eq_of_ne (hne 1 (by decide))).trans h1.symm
    · exact Finsupp.single_eq_same
  have h01 : gen 1 ≠ gen 0 := fun h => absurd (gen_bijective.1 h) (by decide)
  constructor
  · rintro ⟨c, hc, hd, hr, -⟩
    exact hc (Finsupp.mem_support_iff.2 fun h0 => hr (hrange c h0 hd))
  · intro h
    refine ⟨Finsupp.single (gen 0) 1, Finsupp.single_mem_supported _ _ h, ?_, ?_, fun c hc => ?_⟩
    · rw [hval, Finsupp.single_eq_of_ne h01, Finsupp.single_zero]
    · rintro ⟨v, hv⟩
      have := DFunLike.congr_fun hv (gen 0)
      rw [hval, Finsupp.single_eq_of_ne (hne 0 (by decide)), Finsupp.single_eq_same] at this
      exact zero_ne_one this
    · rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (c (gen 0)) with h0 | h0
      · exact Or.inl (hrange c h0 hc)
      · refine Or.inr (hrange _ (by simp [h0]) ?_)
        rw [map_sub, hc, hval, Finsupp.single_eq_of_ne h01, Finsupp.single_zero, sub_zero]

/-- The gradings up to constants. -/
theorem isRelativeGrading_iff {M A : Gen → ℤ} :
    IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ lowerCurve)
      (range ∘ upperCurve) wPoint zPoint M A ↔
        (M (gen 0) = M (gen 1) + 1 ∧ M (gen 2) = M (gen 1) - 1) ∧
          A (gen 0) = A (gen 1) + 1 ∧ A (gen 2) = A (gen 1) - 1 := by
  constructor
  · rintro ⟨hM, hA⟩
    obtain ⟨φ₀⟩ := exists_class_from_middle 0
    obtain ⟨φ₂⟩ := exists_class_from_middle 2
    have h1 := hM (gen 1) (gen 0) φ₀ 1 1 ((isMaslovIndex_iff _ _).2 rfl)
      ((multiplicity_wPoint_iff _ _).2 rfl)
    have h2 := hM (gen 1) (gen 2) φ₂ 1 0 ((isMaslovIndex_iff _ _).2 rfl)
      ((multiplicity_wPoint_iff _ _).2 rfl)
    have h3 := hA (gen 1) (gen 0) φ₀ 1 0 ((multiplicity_wPoint_iff _ _).2 rfl)
      ((multiplicity_zPoint_iff _ _).2 rfl)
    have h4 := hA (gen 1) (gen 2) φ₂ 0 1 ((multiplicity_wPoint_iff _ _).2 rfl)
      ((multiplicity_zPoint_iff _ _).2 rfl)
    omega
  · rintro ⟨⟨h0, h2⟩, h0', h2'⟩
    refine ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩ <;>
      obtain ⟨i, rfl⟩ := gen_bijective.2 x <;> obtain ⟨j, rfl⟩ := gen_bijective.2 y
    · have e1 := (isMaslovIndex_iff φ μ).1 hμ
      have e2 := (multiplicity_wPoint_iff φ n).1 hn
      subst e1 e2
      fin_cases i <;> fin_cases j <;> simp [height] <;> omega
    · have e1 := (multiplicity_wPoint_iff φ nw).1 hw
      have e2 := (multiplicity_zPoint_iff φ nz).1 hz
      subst e1 e2
      fin_cases i <;> fin_cases j <;> simp <;> omega

/-- The sum of the Euler characteristic over the three crossings. -/
theorem eulerSum_eq (M A : Gen → ℤ) : IsKnotFilteredComplex.eulerSum M A =
    ∑ i : Fin 3, ((M (gen i)).negOnePow : ℤ) • (LaurentPolynomial.T (A (gen i)) : ℤ[T;T⁻¹]) :=
  (finsum_eq_sum_of_fintype _).trans ((Equiv.ofBijective gen gen_bijective).sum_comp
    fun x => ((M x).negOnePow : ℤ) • (LaurentPolynomial.T (A x) : ℤ[T;T⁻¹])).symm

/-- The normalised Alexander polynomial of the knot. -/
theorem isNormalizedAlexanderPolynomial_knot_iff (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsNormalizedAlexanderPolynomial ↥Manifold3.TrefoilDiagram.knot.complement Δ ↔
      Δ = LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) := by
  rw [← Alexander.NormalizedPolynomialSanity.isNormalizedAlexanderPolynomial_trefoil_iff
    (by decide)]
  exact and_congr_left' ((Knot.torusKnot_isotopic_swap 2 3 (by decide) (by decide)).trans
    Manifold3.TrefoilDiagram.isotopic_torusKnot_knot |>.isAlexanderPolynomial_complement_iff Δ).symm

/-- Of the shifts of `T - 1 + T⁻¹` only the one by zero is this polynomial. -/
theorem eq_zero_of_shift {a : ℤ} (h : (LaurentPolynomial.T (a + 1) - LaurentPolynomial.T a +
      LaurentPolynomial.T (a - 1) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1)) : a = 0 := by
  have key := fun n : ℤ => congrArg (fun p : ℤ[T;T⁻¹] => p.coeff n) h
  simp only [← LaurentPolynomial.T_zero, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply, Finsupp.sub_apply, LaurentPolynomial.T_apply] at key
  have k1 := key (a + 1)
  have k2 := key (a - 1)
  rw [if_pos rfl, if_neg (by omega), if_neg (by omega)] at k1
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl] at k2
  have h1 : a = 0 ∨ a = -2 := by split_ifs at k1 <;> omega
  have h2 : a = 0 ∨ a = 2 := by split_ifs at k2 <;> omega
  omega

/-- The moduli spaces of index one are finite. -/
theorem hasFiniteModuli (hJ : IsRegularPath J) : IsKnotFilteredComplex.HasFiniteModuli
    SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve) J := by
  have hfin : ∀ {α : Type} {s : Set α}, Odd s.ncard → s.Finite := fun {α s} h =>
    finite_of_ncard_ne_zero fun h0 => by simp [h0] at h
  refine ⟨hJ.isPath, fun x y φ hμ => ?_⟩
  obtain ⟨i, rfl⟩ := gen_bijective.2 x
  obtain ⟨j, rfl⟩ := gen_bijective.2 y
  have hij : i = 1 ∧ j = 0 ∨ i = 1 ∧ j = 2 := by
    have := (isMaslovIndex_iff φ 1).1 hμ
    revert this
    fin_cases i <;> fin_cases j <;> simp [height]
  have := subsingleton_whitneyClass i j
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Subsingleton.elim pointedClass φ ▸ hfin hJ.odd_pointed
  · exact Subsingleton.elim freeClass φ ▸ hfin hJ.odd_free

/-- The Alexander gradings `1, 0, -1`. -/
def alexanderGrading (x : Gen) : ℤ := 1 - ((genIndex x : ℕ) : ℤ)

/-- **The knot-filtered complex of the trefoil.**  For a regular path these gradings and the count
of discs form it, and nothing else does. -/
theorem isKnotFilteredComplex_iff (hJ : IsRegularPath J) {M A : Gen → ℤ}
    {δ : (Gen →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (Gen →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {C : ℤ → AddSubgroup (Gen →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {F : ℤ → Submodule (ZMod 2) (Gen →₀ MvPolynomial (Fin 1) (ZMod 2))} :
    IsKnotFilteredComplex (range ∘ lowerCurve) (range ∘ upperCurve) wPoint zPoint J
      Manifold3.TrefoilDiagram.knot M A δ C F ↔ M = maslovGrading ∧ A = alexanderGrading ∧
        δ = delta J ∧ (∀ e, C e = maslovPiece M e) ∧
          ∀ s, F s = IsKnotFilteredComplex.level A s := by
  constructor
  · intro h
    obtain ⟨⟨h0, h2⟩, h0', h2'⟩ := isRelativeGrading_iff.1 h.relative
    have hM := isSphereHomology_hat_iff.1 (hatDifferential_eq hJ ▸ h.hat_homology)
    have hA := (isNormalizedAlexanderPolynomial_knot_iff _).1 h.euler
    have hb : A (gen 1) = 0 := by
      have e1 : M (gen 1) = -1 := by omega
      have e2 : M (gen 2) = -2 := by omega
      have e3 : (2 : ℤ).negOnePow = 1 := by decide
      rw [eulerSum_eq, Fin.sum_univ_three, hM, e1, e2, h0', h2'] at hA
      exact eq_zero_of_shift (by simpa [e3, ← sub_eq_add_neg] using hA)
    refine ⟨funext fun x => ?_, funext fun x => ?_, h.differential_eq, h.piece_eq, h.level_eq⟩ <;>
      obtain ⟨i, rfl⟩ := gen_bijective.2 x
    · fin_cases i <;> simp [maslovGrading] <;> omega
    · fin_cases i <;> simp [alexanderGrading] <;> omega
  · rintro ⟨rfl, rfl, rfl, hC, hF⟩
    exact ⟨isDiagramOf, rfl, hasFiniteModuli hJ, hJ.transverse,
      isRelativeGrading_iff.2 (by simp [maslovGrading, alexanderGrading]),
      hatDifferential_eq hJ ▸ isSphereHomology_hat_iff.2 (by simp [maslovGrading]),
      (isNormalizedAlexanderPolynomial_knot_iff _).2 (by
        simp [eulerSum_eq, Fin.sum_univ_three, maslovGrading, alexanderGrading, sub_eq_add_neg]),
      hC, hF⟩

end FurtherTheory.TrefoilDiagram
