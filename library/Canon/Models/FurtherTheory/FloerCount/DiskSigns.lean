/-
The sign of a regular disc of index one and the signed count of an embedded bigon.
-/
import Canon.Lemmas.FloerApplications.Signs.DiskSignChart
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Models.FurtherTheory.FloerCount.OrbitCount

/-!
# Signed counts of regular discs

In a coherent system of orientations a regular disc of Maslov index one has the sign `1` or `-1`.
For the complex structure a class whose domain is an embedded bigon has one disc up to translation
and it is regular, so the signed count of the class is `1` or `-1`.  The statements are in a form
that examples can import.

## Main results

* `FurtherTheory.FloerCount.diskSign_eq_one_or_of_isRegularDisc`: the sign of a regular disc.
* `FurtherTheory.FloerCount.exists_eq_singleton_of_bigonModel`: the one disc of a bigon.
* `FurtherTheory.FloerCount.finsum_diskSign_eq_one_or_of_bigonModel`: its signed count.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR FarFloer.Signs

noncomputable section

namespace FurtherTheory.FloerCount

section Chart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ : Set X} {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b} {S : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)} {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}

/-- In a chart around a disc where the linearised equation is onto with a line as kernel, the sign
is `1` or `-1`. -/
theorem diskSign_eq_one_or_of_piece (hI : Orientation.complexPath d X ∈ 𝒥)
    (hF : F.ExtendsLocally) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hJm : J ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥)
    (hc : IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R) (hr : r < ρ)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (a : X) b) (hne : ∃ z, u z ≠ (a : X))
    {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ) (huO : u ∈ O)
    (P : GLUA.Piece hW) (hco : IsFamilyCoefficients P.coeff Φ (fun _ => J) r)
    (hξ : IsSectionOf Φ ρ P.sol u)
    (hsurj : Function.Surjective (fderiv ℝ (equation (p := p) Φ fun _ => J) P.sol))
    (hker : Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ fun _ => J) P.sol).ker = 1) :
    o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1 := by
  obtain ⟨p₀, hp₀, ℓ, -, -, -, hbij, e⟩ := exists_diskSign_eq_familySign (o := o) hI hF hp hp' hL
    hJm hs hc hr hu hsm hends hne hO huO P hco hξ hsurj hker
  obtain ⟨-, hwu, hφ, -⟩ := id hu
  have hf := isDecayingSection_rep hc hsm hends hξ
  rw [e]
  exact Orientation.familySign_eq_one_or hI hF hL.toIsTamedJoining
    (hφ ▸ hL.isOver hc hf hwu hξ.2)
    (hL.isFraming_memberRep_eval hp hp' hF hc hwu hf hξ.2 ⟨Ioo_subset_Icc_self hp₀.1, mem_univ _⟩
      hbij)

end Chart

variable {D : PointedDiagram}

/-- The constant family of a path of the data is a straight joining. -/
theorem isStraightJoining_const (A : NearlySymmetricData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (S : ℝ) :
    IsStraightJoining (lowerTorus D) (upperTorus D) (fun _ => J) S := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  exact ⟨(Orientation.isTamedPath_of_isNearlySymmetricPathFor hdiag hg D.isCurveFamily_lower
      D.isCurveFamily_upper
      (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
      (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp) hVT
      hJ).isTamedJoining S,
    fun _ _ hz => TorusChart.exists_straightening_lower A hJ hz,
    fun _ _ hz => TorusChart.exists_straightening_upper A hJ hz⟩

/-- **A regular disc of index one has a sign**: every coherent system over a set that holds the
paths of the data gives its orbit `1` or `-1`. -/
theorem diskSign_eq_one_or_of_isRegularDisc (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {x y : D.Generator}
    {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 y.1 φ,
      IsRegularDisc p J (lowerTorus D) (upperTorus D) x.1 y.1 u)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 y.1 φ) :
    o.diskSign (x := x) (y := y) J φ O = 1 ∨ o.diskSign (x := x) (y := y) J φ O = -1 := by
  have hI : HasDiscIndex A p := hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A)
  obtain ⟨r, hr, hOr⟩ := id hO
  obtain ⟨hJc, hrW, hrφ, hhol⟩ := id hr
  have hd := (mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hr
  obtain ⟨hsm, hends⟩ := hasSmoothDiscs A x y ⟨J, hJ⟩ r hd.1
  have hne := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2 hμ one_ne_zero hrW hrφ
  -- a chart family with the disc well inside
  obtain ⟨e, he, hye, hy0, heflat⟩ := GLUA.exists_generatorChart A.toNearlySymmetricData hJ y
  obtain ⟨T, hT, hTinj, hT₀, hT₁⟩ := GLUA.exists_rotation D.d
  obtain ⟨hy, hx⟩ := GLUA.stripForm_limits hrW
  obtain ⟨G, U, R, hG, -⟩ := GLUA.exists_discCoordinates_diagram A ⟨J, hJ⟩ x y
    (contMDiffOn_stripForm_of_smooth hsm) (StripDisc.stripForm_mem_of_zero hrW)
    (StripDisc.stripForm_mem_of_one hrW) hy hx he ⟨hye, hy0⟩ heflat hT hTinj hT₀ hT₁
  obtain ⟨ρ, hρ, h⟩ := hG.exists_sectionChart (p := p) hrW hsm hends x.2 y.2
    (GLUA.isFlattened_upperTorus A.toNearlySymmetricData hJ)
    (GLUA.isFlattened_lowerTorus A.toNearlySymmetricData hJ)
  obtain ⟨R₀, -, h⟩ := h ρ ⟨hρ, le_rfl⟩
  obtain ⟨δ, hδ, h⟩ := h (R₀ + 1) (lt_add_one R₀)
  obtain ⟨Φ, Ψ, W, hc, -, ξ, hξ, hb⟩ := h δ ⟨hδ, le_rfl⟩
  have hnear := fun q hq => mem_and_norm_le_of_isSectionOf hc hξ hb (q := q) hq
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  obtain ⟨N, em, Tg⟩ := A.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    Tg.isClosedEmbedding.isEmbedding.comapMetricSpace em
  have hreg' := GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J, hJ⟩) hp hp'
    hI hμ hr (hreg r hr) hc hW (half_lt_self hρ) hnear
  obtain ⟨P, Φc, hP⟩ := GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))) hp hp' hc
    (half_pos hρ) (half_lt_self hρ) hJc hrW hhol hsm hends hne hnear hreg'
  have hco := isFamilyCoefficients_of_isClampedChart hc (half_lt_self hρ) hP.isClamped
  have hsec : IsSectionOf Φ ρ P.sol r :=
    (Orientation.eq_of_rep_eqOn fun q hq => (hP.rep_sol hq).trans (hξ.eq_inverse hc hq).2 :
      P.sol = ξ) ▸ hξ
  obtain ⟨hsur, hker⟩ := hreg' P.coeff hP.isClamped P.sol P.inBall (by
    filter_upwards [hW.coeFn_jets P.sol, CR.rep_ae_eq P.sol,
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z h₁ h₂ hz
    exact h₁.1.trans (h₂.trans (hP.rep_sol hz)))
  rw [← fderiv_equation_sol P hco] at hsur hker
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hscaled : ∀ c ∈ Icc (0 : ℝ) 1, A.IsPath (Scaling.scaledPath (fun _ _ => c) J) :=
    fun c hc => Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hJ contMDiffOn_const
      fun _ _ _ => hc
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  refine diskSign_eq_one_or_of_piece (o := o) (a := x) (b := y) ?_ hF hp hp'
    (isStraightJoining_const A.toNearlySymmetricData hJ 0) (h𝒥 J hJ)
    (fun c hc => h𝒥 _ (hscaled c hc)) hc (half_lt_self hρ) hr hsm hends ?_ hO (hOr ▸ ?_) P hco
    hsec hsur hker
  · refine h𝒥 _ (?_ : A.IsPath _)
    exact Orientation.scaledPath_zero (d := D.d) (X := SymmetricProductSpace D.Surface D.d) J ▸
      hscaled 0 (left_mem_Icc.2 zero_le_one)
  · obtain ⟨z, z', hz⟩ := hne
    by_contra! hne'
    exact hz (by rw [hne' z, hne' z'])
  · exact ⟨0, by simp, fun z z' h => congrArg r (Subtype.ext (by simpa using h.symm))⟩

open FloerAnalysis.NICE in
/-- **One disc for an embedded bigon.**  If a class is the only one with its domain and this domain
is an embedded bigon, then for the complex structure the class has one disc up to translation, and
its discs are regular. -/
theorem exists_eq_singleton_of_bigonModel (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (huniq : ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f → ψ = φ)
    (M : BigonModel ((Cells.cellPair D).circles false) ((Cells.cellPair D).circles true) x.1 y.1)
    (hf₁ : ∀ q ∈ (Cells.cellPair D).off, q ∈ M.chart.param '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ (Cells.cellPair D).off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0) :
    (∃ O, unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ = {O}) ∧
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
          (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
        IsRegularDisc p (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v := by
  have hindex : HasDiscIndex A p := hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A)
  set J₀ : A.PathsOf := ⟨_, A.isPath_complexStructurePath⟩
  obtain ⟨u, hW, hu, -, hone, g, hg, hpts⟩ := exists_singleton_bigon M
    (isClosed_circles (Cells.cellPair D) false) (isClosed_circles (Cells.cellPair D) true)
    (pairwise_disjoint_circles (Cells.cellPair D) false)
    (pairwise_disjoint_circles (Cells.cellPair D) true) (Cells.cellPair D).dense_off hf₁ hf₀
  obtain ⟨hsm, hends⟩ := isSmooth_and_hasExponentialEnds D A J₀.1 J₀.2 x y
    (Quot.mk _ ⟨u, hW⟩) u ⟨J₀.2.1, hW, rfl, hu⟩
  obtain ⟨W, hvar⟩ := exists_isVariationFamily_bigon D.isCurveFamily_lower
    D.isCurveFamily_upper M hg hpts hsm hends
  have hφ : unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ = {{v | IsTranslate u v}} := by
    refine Eq.trans ?_ hone
    exact Subset.antisymm (subset_biUnion_of_mem (u := fun ψ => unparametrizedModuli
        𝓘(ℝ, Fin D.d → ℂ) J₀.1 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ) hf)
      (iUnion₂_subset fun ψ hψ => (huniq ψ hψ) ▸ subset_rfl)
  refine ⟨⟨_, hφ⟩, fun v hv => ?_⟩
  have horb : {w | IsTranslate v w} ∈ ({{w | IsTranslate u w}} : Set (Set _)) :=
    hφ ▸ ⟨v, hv, rfl⟩
  obtain ⟨hdisc, -⟩ := (mem_moduliSpace_iff_isDisc (A := A) (J := J₀)).1 hv
  have hvv : v ∈ {w | IsTranslate v w} := by
    simpa [translate_eq_comp_diskShift, diskShift_zero] using GLUB.isTranslate_translate 0 v
  obtain ⟨W', hW'⟩ := hvar.exists_of_isTranslate
    (show v ∈ {w | IsTranslate u w} from (mem_singleton_iff.1 horb) ▸ hvv)
  exact isRegularDisc_complexStructure A hp hp' hindex hdisc hW'

/-- **The signed count of an embedded bigon** for the complex structure is `1` or `-1`, in every
coherent system over a set that holds the paths of the data. -/
theorem finsum_diskSign_eq_one_or_of_bigonModel (A : AnalyticData D) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (huniq : ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f → ψ = φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (M : NICE.BigonModel ((Cells.cellPair D).circles false) ((Cells.cellPair D).circles true)
      x.1 y.1)
    (hf₁ : ∀ q ∈ (Cells.cellPair D).off, q ∈ M.chart.param '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ (Cells.cellPair D).off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :
    let n := ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
      o.diskSign (x := x) (y := y)
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) φ O
    n = 1 ∨ n = -1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨⟨O, hO⟩, hreg⟩ := exists_eq_singleton_of_bigonModel A hp ENNReal.ofNat_ne_top hf huniq M
    hf₁ hf₀
  have e := (finsum_mem_congr hO fun _ _ => rfl).trans (finsum_mem_singleton
    (f := fun O => o.diskSign (x := x) (y := y)
      (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) φ O) (a := O))
  intro n
  rw [show n = _ from e]
  exact diskSign_eq_one_or_of_isRegularDisc A hp ENNReal.ofNat_ne_top h𝒥 o
    A.isPath_complexStructurePath hμ hreg (hO.ge rfl)

end FurtherTheory.FloerCount

end
