/-
The signs of the linearised monopole equations at complex linear limits.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PairStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovingStructures

/-!
# Signs at complex linear limits

Let the complex structure of pairs over a cylinder carry smooth pairs on a four-manifold with ends
to smooth pairs.  Coherent signs of the linearised monopole equations at complex linear limits are
the complex ones, up to one sign for all such limits and all metrics.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreCoherent.exists_isMultiple_complexSigns`: **one
  sign** for all limits and metrics.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_isComplexSign`: the sign of a
  continuation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold MeasureTheory WithLp
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A path from the given metric to `G`. -/
private theorem exists_metricPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} (G : T.Metric) :
    ∃ (L : ℝ → T.Metric) (c : ℝ → ℝ), Continuous L ∧ Continuous c ∧ L 0 = 1 ∧ L 1 = G ∧
      ∀ t x, (L t).toFun x = (1 - c t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + c t • G.toFun x := by
  have h01 (t : ℝ) : smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩
  obtain ⟨K, hK, h⟩ := G.exists_isCompact
  have h1 (t : ℝ) (x : M) (hx : x ∉ K) : (1 - smoothTransition t) •
      (1 : Matrix (Fin 4) (Fin 4) ℝ) + smoothTransition t • G.toFun x = 1 := by
    rw [h x hx, ← add_smul, sub_add_cancel, one_smul]
  let L (t : ℝ) : T.Metric := ⟨.line 1 G.toStretch (fun _ => .one) G.posDef ⟨_, h01 t⟩, fun x =>
    convex_posDef 4 .one (G.posDef x) (sub_nonneg.2 (h01 t).2) (h01 t).1 (sub_add_cancel 1 _),
      K, hK, h1 t⟩
  have hL : MetricFrame.IsSmoothFamily fun t => (L t).toStretch :=
    (MetricFrame.isSmoothFamily_const 1).line (MetricFrame.isSmoothFamily_const G.toStretch)
      (fun _ _ => .one) (fun _ => G.posDef) smoothTransition.contDiff h01
  have h2 {G G' : T.Metric} (h : G.toFun = G'.toFun) : G = G' := by
    obtain ⟨G, _, _⟩ := G
    obtain ⟨G', _, _⟩ := G'
    obtain rfl : G = G' := MetricFrame.Stretch.ext h
    rfl
  refine ⟨L, smoothTransition, hL.continuous_metric hK h1, smoothTransition.continuous,
    h2 (funext fun x => ?_), h2 (funext fun x => ?_), fun _ _ => rfl⟩
  · show (1 - smoothTransition 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + smoothTransition 0 • _ = 1
    simp
  · show (1 - smoothTransition 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + smoothTransition 1 • _ = _
    simp

/-- The matrices of a straight line. -/
private theorem matrixMap_line (s : ℝ) (m : Matrix (Fin 4) (Fin 4) ℝ) (p : PairSpace) :
    matrixMap ((1 - s) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + s • m) p =
      (1 - s) • p + s • matrixMap m p := by
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · show Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - s) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + s • m) p.fst =
      (1 - s) • p.fst + s • Matrix.toEuclideanCLM (𝕜 := ℝ) m p.fst
    rw [map_add, map_smul, map_smul, map_one]
    rfl
  · show p.snd = (1 - s) • p.snd + s • p.snd
    rw [← add_smul, sub_add_cancel, one_smul]

namespace SliceDatum

variable {D : SliceDatum} {ε : ℝ} (hε : ε * ε = 1)

/-- Operators over the cylinder with complex linear limits. -/
private theorem isAlmostComplex_of_mem_lines {s t : D.ComplexTerm}
    {K : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hK : K ∈ D.lines ε hε s.1 t.1) : PropertyP.IsAlmostComplex D.jetsI D.lpI K := by
  exact MetricBundle.isAlmostComplex_of_mem_lineOperators (Ψ := D.metric.cylinderEnd ε hε)
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    D.isIdentification_pairs (A := D.jetsI) (A' := D.lpI) (Y := fun _ => pairI)
    (Y' := fun _ => pairI) coeFn_jetValue_jetsI coeFn_lpI jetsI_comp_jetsI lpI_comp_lpI
    (line_comp_jetsI s.2.1) (line_comp_jetsI t.2.1) hK

/-- At complex linear limits the signs over a cylinder are the complex ones. -/
theorem NormalSigns.isMultiple_complexSigns (σ : D.NormalSigns) (s t : D.ComplexTerm) :
    IsMultiple 1 (D.lines ε hε s.1 t.1) (endSigns ε σ.line (.inr s) (.inr t))
      (complexSigns D.jetsI D.lpI) :=
  isMultiple_endSigns_of_neg (𝒟 := fun ε hε (s t : D.Label) => D.lines ε hε s.term t.term) hε
    (fun h h' _ _ => lines_of_neg h' h rfl _ _)
    (fun h => (σ.isNormalLine h).eq_given (mem_range_self s) (mem_range_self t))
    fun h => (σ.isNormalLine h).eq_given (mem_range_self t) (mem_range_self s)

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T}

namespace SpincBundle.Ends

variable {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ}

section Path

variable (W : S.Ends N ε) (G : T.Metric)
include W

/-- The frames of a metric carry the pairs isomorphically. -/
private theorem exists_equiv : ∃ P : S.pairs.jets ≃L[ℝ] S.pairs.jets, ∀ u,
    S.pairs.jetValue (P u) =ᵐ[T.volume] fun x => matrixMap (G.toFun x) (S.pairs.jetValue u x) := by
  obtain ⟨K, hK, hG⟩ := G.exists_isCompact
  have h1 (x : M) := (G.det_pos x).ne'.isUnit
  obtain ⟨P, hP⟩ := W.exists_jetValue_eq_matrixMap hK hG
    fun u hu => (isSmooth_matrixMap_iff G.toStretch).2 hu
  obtain ⟨Q, hQ⟩ := W.exists_jetValue_eq_matrixMap (G := G.toStretch.inv) hK
    (fun x hx => (congrArg (·⁻¹) (hG x hx)).trans inv_one) fun u hu =>
      (isSmooth_matrixMap_iff G.toStretch).1 (by
        convert hu using 2 with x
        exact matrixMap_matrixMap_inv (h1 x) _)
  refine ⟨.equivOfInverse P Q (fun u => S.pairs.injective_jetValue (Lp.ext ?_)) fun u =>
    S.pairs.injective_jetValue (Lp.ext ?_), hP⟩
  · filter_upwards [hQ (P u), hP u] with x h2 h3
    exact h2.trans ((congrArg _ h3).trans (matrixMap_inv_matrixMap (h1 x) _))
  · filter_upwards [hP (Q u), hQ u] with x h2 h3
    exact h2.trans ((congrArg _ h3).trans (matrixMap_matrixMap_inv (h1 x) _))

/-- A path of metrics along which the complex structure of pairs is continuous. -/
private theorem exists_isPairI_path
    (hI : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => pairI (u x)) :
    ∃ (L : ℝ → T.Metric) (A : ℝ → S.pairs.jets →L[ℝ] S.pairs.jets), Continuous L ∧ Continuous A ∧
      L 0 = 1 ∧ L 1 = G ∧ ∀ t, S.IsPairI (L t) (A t) := by
  obtain ⟨L, c, hL, hc, hL0, hL1, h⟩ := exists_metricPath G
  choose P hP using fun t => W.exists_equiv (L t)
  obtain ⟨A, hA⟩ := W.exists_isPairI hI 1
  have h1 : Continuous fun t => (1 - c t) • .id ℝ S.pairs.jets +
    c t • (P 1 : S.pairs.jets →L[ℝ] S.pairs.jets) := by fun_prop
  have h2 : Continuous fun t => (P t : S.pairs.jets →L[ℝ] S.pairs.jets) := h1.congr fun t => by
    refine ContinuousLinearMap.ext fun u => S.pairs.injective_jetValue (Lp.ext ?_)
    show S.pairs.jetValue ((1 - c t) • u + c t • P 1 u) =ᵐ[T.volume] S.pairs.jetValue (P t u)
    rw [map_add, map_smul, map_smul]
    filter_upwards [Lp.coeFn_add ((1 - c t) • S.pairs.jetValue u) (c t • S.pairs.jetValue (P 1 u)),
      Lp.coeFn_smul (1 - c t) (S.pairs.jetValue u), Lp.coeFn_smul (c t) (S.pairs.jetValue (P 1 u)),
      hP t u, hP 1 u] with x h3 h4 h5 h6 h7
    rw [h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7, hL1, h, matrixMap_line]
  have h3 : Continuous fun t => ((P t).symm : S.pairs.jets →L[ℝ] S.pairs.jets) :=
    continuous_iff_continuousAt.2 fun t => by
      have h4 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (P t)).continuousAt.tendsto.comp
        (h2.tendsto t)
      rw [ContinuousLinearMap.inverse_equiv] at h4
      exact h4.congr fun t => ContinuousLinearMap.inverse_equiv (P t)
  refine ⟨L, fun t => (P t).symm ∘L A ∘L P t, hL, h3.clm_comp (continuous_const.clm_comp h2), hL0,
    hL1, fun t u => ?_⟩
  have h4 := hP t ((P t).symm (A (P t u)))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h4
  filter_upwards [h4, hA (P t u), hP t u] with x h5 h6 h7
  have h8 (p : PairSpace) : matrixMap ((1 : T.Metric).toFun x) p = p := congrArg (· p) matrixMap_one
  rw [h8, h8, h7] at h6
  exact h5.symm.trans h6

end Path

variable {W : S.Ends N ε} (hI : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => pairI (u x))
  [DecidableEq κ] (hN : ∀ k, (N k).IsRegular)
include hI hN

section Signs

variable {χ : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ}
  {σ₀ : ∀ k, (N k).Label → (N k).Label →
    BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
  {σ : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
  (hσ : W.AreCoherent χ σ₀ σ)
  (h₀ : ∀ k (s t : (N k).ComplexTerm), IsMultiple 1
    ((N k).lines (ε k) (W.sign_mul_self k) s.1 t.1) (σ₀ k (.inr s) (.inr t))
    (complexSigns (N k).jetsI (N k).lpI))
  (hχ : ∀ (x : ∀ k, (N k).ComplexTerm) k (t : (N k).ComplexTerm),
    χ (fun k => .inr (x k)) k (.inr t) = 1)
include hσ h₀ hχ

/-- The signs for the given metric. -/
private theorem exists_isMultiple_complexSigns_one {A : S.pairs.jets →L[ℝ] S.pairs.jets}
    (hA : S.IsPairI 1 A) : ∃ c, c * c = 1 ∧ ∀ x : ∀ k, (N k).ComplexTerm,
      IsMultiple c (W.operators (fun k => .inr (x k)) 1)
        (complexSigns A (pairI.compLpL 2 T.volume)) (σ (fun k => .inr (x k)) 1) := by
  let f (k : κ) (s : (N k).ComplexTerm) : (N k).Label := .inr s
  have h := ((W.hasEnds_isMoving hN).1 1).comp f
  have hA' : pairI.compLpL 2 T.volume ∘L pairI.compLpL 2 T.volume = -.id ℝ _ :=
    compLpL_comp_self (ContinuousLinearMap.ext pairI_pairI)
  have h1 (x : ∀ k, (N k).ComplexTerm) : ∀ K ∈ W.operators (fun k => f k (x k)) 1,
      PropertyP.IsAlmostComplex A (pairI.compLpL 2 T.volume) K :=
    fun K hK => W.isAlmostComplex_of_mem_operators hI hA hK
  have h2 (k : κ) (s t : (N k).ComplexTerm) :
      ∀ K ∈ (N k).lines (ε k) (W.sign_mul_self k) s.1 t.1,
        PropertyP.IsAlmostComplex (N k).jetsI (N k).lpI K :=
    fun K hK => SliceDatum.isAlmostComplex_of_mem_lines _ hK
  refine h.exists_isMultiple (σ₀ := fun k _ _ => complexSigns (N k).jetsI (N k).lpI)
    (χ := fun _ _ _ => 1) (fun k s t => ?_) (fun _ _ _ => one_mul 1)
    (fun x => (h.isOperatorClass x).orients_complexSigns hA.comp_self hA' (h1 x))
    (fun x => (hσ.orientsMoving _).orients 1) (fun x k t => ?_) fun x k t => ?_
  · exact (SliceDatum.isGlueing_lines (hN k).hasRegularLines (ε k) (W.sign_mul_self k) 0 (f k s)
      (f k s) (f k t)).whole.orients_complexSigns SliceDatum.jetsI_comp_jetsI
        SliceDatum.lpI_comp_lpI (h2 k s t)
  · exact (h.isGlueing x k t).isExhausting.exists_complexSigns_eq (W.eventually_isComplex hA k)
      (fun _ => hA.comp_self) (fun _ => hA') hA.comp_self hA' SliceDatum.jetsI_comp_jetsI
        SliceDatum.lpI_comp_lpI (fun _ => h1 _) (h1 x) (h2 k _ _)
  · have h3 := hσ.multiplies (fun j => f j (x j)) k (f k t) 1
    have h4 : χ (fun j => f j (x j)) k (f k t) = 1 := hχ x k t
    have h5 : (fun j => f j (update x k t j)) = update (fun j => f j (x j)) k (f k t) :=
      funext fun j => apply_update f x k t j
    rw [h4, ← h5] at h3
    have h6 := (h.isGlueing x k t).multiplies_of_isMultiple h3 (.refl _ _) (.refl _ _)
      (h₀ k (x k) t) (one_mul 1) (one_mul 1)
    simpa only [one_mul] using h6

/-- **The signs at complex linear limits** are the complex ones, up to one sign for all limits and
metrics. -/
theorem AreCoherent.exists_isMultiple_complexSigns : ∃ c, c * c = 1 ∧
    ∀ (x : ∀ k, (N k).ComplexTerm) (G : T.Metric) A, S.IsPairI G A →
      IsMultiple c (W.operators (fun k => .inr (x k)) G)
        (complexSigns A (pairI.compLpL 2 T.volume)) (σ (fun k => .inr (x k)) G) := by
  obtain ⟨A₀, hA₀⟩ := W.exists_isPairI hI 1
  obtain ⟨c, hc, h1⟩ := exists_isMultiple_complexSigns_one hI hN hσ h₀ hχ hA₀
  refine ⟨c, hc, fun x G A hA => ?_⟩
  obtain ⟨L, B, hL, hB, hL0, rfl, h2⟩ := W.exists_isPairI_path G hI
  have h3 := (hσ.orientsMoving fun k => .inr (x k)).comap hL
  have h4 := h3.toIsMoving.orientsMoving_complexSigns_of_continuous (J := B)
    (J' := fun _ => pairI.compLpL 2 T.volume) (fun t => (h2 t).comp_self)
    (fun _ => compLpL_comp_self (ContinuousLinearMap.ext pairI_pairI)) hB continuous_const
    fun t K hK => W.isAlmostComplex_of_mem_operators hI (h2 t) hK
  obtain rfl := (h2 1).eq hA
  refine h4.isMultiple h3 (z₀ := 0) ?_ 1
  have h5 := h2 0
  rw [hL0] at h5 ⊢
  exact h5.eq hA₀ ▸ h1 x

end Signs

/-- **The signs at complex linear limits** of signs in normal form. -/
theorem NormalSigns.exists_isMultiple_complexSigns {r : κ → ℕ}
    {p : ∀ k, (N k).CriticalClass → ZMod 2} {s : ∀ k, (N k).NormalSigns}
    {ρ : ∀ k, (N k).metric.FormTerm} {o : FormSigns T} (σ : W.NormalSigns r p s ρ o) :
    ∃ c, c * c = 1 ∧ ∀ (x : ∀ k, (N k).ComplexTerm) (G : T.Metric) A, S.IsPairI G A →
      IsMultiple c (W.operators (fun k => .inr (x k)) G)
        (complexSigns A (pairI.compLpL 2 T.volume)) (σ.sign (fun k => .inr (x k)) G) :=
  σ.areCoherent.exists_isMultiple_complexSigns hI hN
    (fun k => (s k).isMultiple_complexSigns (W.sign_mul_self k))
    fun x k t => by simp [endSign, SliceDatum.Label.degree]

end SpincBundle.Ends

/-- **The sign of a continuation** at complex linear limits exists. -/
theorem SpincBundle.Continuation.exists_isComplexSign {N N' : CountedDatum}
    (W : S.Continuation N N')
    (hI : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => pairI (u x)) :
    ∃ η, W.IsComplexSign η := by
  obtain ⟨ρ, o, σ, h⟩ := W.exists_signs_eq
  obtain ⟨c, hc, h1⟩ := σ.exists_isMultiple_complexSigns hI isRegular_slices
  exact ⟨.mkOfMulEqOne c c hc, ρ, o, σ, h, h1⟩

end FurtherProofs.MonopoleKnot
