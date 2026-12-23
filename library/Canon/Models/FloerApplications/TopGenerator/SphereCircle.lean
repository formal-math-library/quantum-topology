/-
The complex of a diagram of the product of the sphere and the circle for a regular path.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.Lemmas.FloerApplications.ContactIndependence.HighestDegree
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircleHomology
import Canon.Published2.RegularPath

/-!
# The two bigons of `S² × S¹`

On the torus of two angles the meridian and a sine wave over it are a diagram of `S² × S¹` with two
crossings.  For the complex structure the discs that are not constant are those of the two bigons
from the first crossing to the second, and they are regular.  With the basepoint outside the bigons
both crossings are torsion and the first lies one degree above the second.

## Main results

* `FarFloer.TopGeneratorModel.isRegular_complexPath`: the path at the complex structure is regular.
* `FarFloer.TopGeneratorModel.exists_signedCount_eq`: what a system of orientations counts.
-/

open scoped Manifold ContDiff ENNReal
open Set hiding inclusion
open HeegaardFloer FloerAnalysis
open FurtherTheory.OrientationSystems FurtherTheory.OrientationSystems.SphereCircle
open SphereCircleFinger (offCircles inclusion)
open FloerTheory.SphereCircleVertex (upperRegion lowerRegion)
open AnalyticDiagram.integralHomology (count)

noncomputable section

namespace FarFloer.TopGeneratorModel

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The discs of the diagram are transverse for the complex structure. -/
theorem isTransverse_complexPath {z : AngleTorus} (hz : inclusion z ∈ offCircles) :
    GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ (diagram hz).lower)
      (range ∘ (diagram hz).upper) (complexPath hz) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : 0 < (diagram hz).genus + 1 - 1 := Nat.one_pos
  let A := AnalyticBridge.data (diagram hz) hd
  have hI : A.IsPath (complexPath hz) := A.isPath_complexStructurePath
  refine FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs
    (FurtherTheory.FloerCount.hasSmoothDiscs A) hp hp' ⟨_, hI⟩ fun x y u hu hne => ?_
  obtain ⟨hw, hol⟩ := hu
  let φ : DiskClass (diagram hz) x y := Quot.mk _ ⟨u, hw⟩
  have hm : u ∈ moduliSpace 𝓘(ℝ, Fin ((diagram hz).genus + 1 - 1) → ℂ) (complexPath hz)
      (torus (range ∘ (diagram hz).lower)) (torus (range ∘ (diagram hz).upper)) x.1 y.1 φ :=
    ⟨hI.1, hw, rfl, hol⟩
  obtain ⟨G, hG⟩ := FurtherTheory.FloerCount.exists_metric_forall_domain_nonneg_and_energy_le
    (AnalyticBridge.pointed (diagram hz) hd)
  obtain ⟨g, hg, hg0, hc⟩ := (hG A _ hI x y φ).1 u hm
  obtain ⟨ha, hb⟩ := curves_eq hz
  rcases FloerTheory.SphereCircleVertex.index_one_or_trivial ha hb x.2 y.2 hg hg0 with h1 | ⟨h0, -⟩
  swap
  · obtain ⟨z, z', h⟩ := hne
    exact absurd ((hc h0 z).trans (hc h0 z').symm) h
  obtain ⟨hx, hy⟩ := eq_of_isMaslovIndex ha hb x.2 y.2 h1
  obtain rfl : x = source hz := Subtype.ext hx
  obtain rfl : y = target hz := Subtype.ext hy
  obtain ⟨s, hs⟩ := exists_eq_bigon ha hb hg hg0
  obtain ⟨f, M, hf, huniq, hf₁, hf₀⟩ := exists_bigonModel ha hb s
  obtain ⟨O, -, hreg⟩ := FurtherTheory.FloerCount.exists_unparametrizedModuli_eq_singleton A hp hp'
    (x := source hz) (y := target hz) hf huniq M hf₁ hf₀
  exact hreg u (hs ▸ hm)

/-- **The path at the complex structure is regular** for the data of the diagram. -/
theorem isRegular_complexPath {z : AngleTorus} (hz : inclusion z ∈ offCircles) :
    Published2.RegularPath.IsRegular (range ∘ (diagram hz).lower) (range ∘ (diagram hz).upper)
      (diagram hz).marked (diagram hz).nearDiagonal (diagram hz).metric (complexPath hz) :=
  have ⟨_, hJ, _⟩ := (diagram hz).exists_isNearlySymmetric
  have h := GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath
    (diagram hz).exists_isNearlySymmetric
  ⟨⟨h, fun _ _ => ⟨hJ, h⟩⟩,
    GenericPaths.isTransverseStripFamily_const_iff.2 (isTransverse_complexPath hz)⟩

/-! ### The basepoint outside the bigons -/

/-- The point `(0, π)` is off the circles. -/
theorem inclusion_outerPoint_mem : inclusion SineBigon.outerPoint ∈ offCircles := by
  have h := SphereCircleFinger.inclusion_torusBasepoint_mem
  rw [offCircles_eq_image h]
  refine mem_image_of_mem _ ?_
  show SineBigon.outerPoint ∈ offCurves (range ∘ (diagram h).lower) (range ∘ (diagram h).upper)
  rintro (hq | hq) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hq
  exacts [SineBigon.outerPoint_notMem_flat k ((congrFun (curves_eq h).1 k).subset hk),
    SineBigon.outerPoint_notMem_wave k ((congrFun (curves_eq h).2 k).subset hk)]

/-- It is outside both bigons. -/
theorem outerPoint_notMem : SineBigon.outerPoint ∉ upperRegion ∧
    SineBigon.outerPoint ∉ lowerRegion := by
  constructor <;> intro hm
  · have := hm.2
    simp [SineBigon.outerPoint, AngleTorus.mk] at this
    linarith [Real.pi_pos]
  · have := hm.2
    simp [SineBigon.outerPoint, AngleTorus.mk, SineBigon.reflect] at this
    linarith [Real.pi_pos]

/-- The diagram of `S² × S¹` with the basepoint outside the bigons. -/
abbrev sphereCircle : AnalyticDiagram FloerTheory.SphereCircleVertex.based.orientation :=
  diagram inclusion_outerPoint_mem

/-- The path at the complex structure. -/
abbrev constantPath : sphereCircle.StructurePath := complexPath inclusion_outerPoint_mem

/-- The first crossing, from which both bigons start. -/
abbrev first : sphereCircle.Generator := source inclusion_outerPoint_mem

/-- The second crossing. -/
abbrev second : sphereCircle.Generator := target inclusion_outerPoint_mem

open Classical in
/-- The first crossing lies one above the second. -/
def height (x : sphereCircle.Generator) : ℤ := if x.1 = SineBigon.upperGen.1 then 1 else 0

theorem height_first : height first = 1 := if_pos rfl

theorem height_eq_zero (x : sphereCircle.Generator) (h : x ≠ first) : height x = 0 :=
  if_neg fun h' => h (Subtype.ext h')

/-- Every class of discs has the difference of the heights as index and multiplicity zero. -/
theorem index_and_multiplicity {x y : sphereCircle.Generator}
    (φ : DiskClass sphereCircle x y) : (∀ μ, IsMaslovIndex (range ∘ sphereCircle.lower)
      (range ∘ sphereCircle.upper) φ μ ↔ μ = height x - height y) ∧
    ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ sphereCircle.lower)
      (range ∘ sphereCircle.upper) sphereCircle.basepoint φ n → n = 0 := by
  classical
  have key : ∀ (a b : Fin 1 → Set AngleTorus), a = range ∘ TorusSlopes.flat →
      b = range ∘ SineBigon.wave 1 → ∀ (x y : SymmetricProductSpace AngleTorus 1)
        (_ : x ∈ torus a ∩ torus b) (_ : y ∈ torus a ∩ torus b)
        (φ : WhitneyClass (torus a) (torus b) x y), (∀ μ, IsMaslovIndex a b φ μ ↔
          μ = (if x = SineBigon.upperGen.1 then 1 else 0) -
            if y = SineBigon.upperGen.1 then 1 else 0) ∧
        ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b SineBigon.outerPoint φ n →
          n = 0 := by
    rintro _ _ rfl rfl x y hx hy φ
    refine ⟨fun μ => (SineBigon.isMaslovIndex_iff_height ⟨x, hx⟩ ⟨y, hy⟩ φ μ).trans
      (Eq.congr_right (congrArg₂ (· - ·) (if_congr Subtype.ext_iff rfl rfl)
        (if_congr Subtype.ext_iff rfl rfl))), fun n hn =>
      SineBigon.multiplicity_outerPoint_eq_zero ⟨x, hx⟩ ⟨y, hy⟩ φ hn⟩
  have h := key _ _ (curves_eq inclusion_outerPoint_mem).1 (curves_eq inclusion_outerPoint_mem).2
    x.1 y.1 x.2 y.2 φ
  refine ⟨fun μ => (h.1 μ).trans (Eq.congr_right (congrArg₂ (· - ·) ?_ ?_)), h.2⟩ <;>
    exact if_congr Iff.rfl rfl rfl

/-- Both crossings are torsion. -/
theorem isTorsionGenerator (y : sphereCircle.Generator) :
    IsTorsionGenerator (range ∘ sphereCircle.lower) (range ∘ sphereCircle.upper)
      sphereCircle.basepoint y := fun φ μ n hμ hn => by
  rw [((index_and_multiplicity φ).1 μ).1 hμ, (index_and_multiplicity φ).2 n hn, sub_self, mul_zero]

/-- They are in one `Spin^c` structure. -/
theorem areInOneSpinClass (x y : sphereCircle.Generator) :
    AreInOneSpinClass (range ∘ sphereCircle.lower) (range ∘ sphereCircle.upper)
      sphereCircle.basepoint x y := by
  have key : ∀ (a b : Fin 1 → Set AngleTorus), a = range ∘ TorusSlopes.flat →
      b = range ∘ SineBigon.wave 1 → ∀ x y : ↥(torus a ∩ torus b),
        AreInOneSpinClass a b SineBigon.outerPoint x y := by
    rintro _ _ rfl rfl x y
    exact SineBigon.exists_class_outerPoint x y
  exact key _ _ (curves_eq inclusion_outerPoint_mem).1 (curves_eq inclusion_outerPoint_mem).2 x y

/-- The height is a lift of the relative grading. -/
theorem isTorsionDegree_height :
    IsTorsionDegree (range ∘ sphereCircle.lower) (range ∘ sphereCircle.upper)
      sphereCircle.basepoint height := fun x y _ _ φ μ n hμ hn => by
  rw [((index_and_multiplicity φ).1 μ).1 hμ, (index_and_multiplicity φ).2 n hn, mul_zero, sub_zero]

/-! ### The counts -/

/-- The signed count of the discs from `x` to `y` with multiplicity `n` for the system `o`. -/
abbrev signedCount (o : sphereCircle.Orientations) (x y : sphereCircle.Generator) (n : ℤ) : ℤ :=
  count SymmetricProductSpace.mk (range ∘ sphereCircle.lower) (range ∘ sphereCircle.upper)
    sphereCircle.basepoint constantPath x.1 y.1
    (fun φ O => CoherentOrientation.diskSign o (x := x) (y := y) constantPath φ O) n

/-- The hat homology over the integers for the system `o`. -/
abbrev hatHomology (o : sphereCircle.Orientations) : ModuleCat (Polynomial ℤ) :=
  sphereCircle.integralHomology o constantPath .hat univ

/-- The hat homology cannot be `ℤ²` and `ℤ/2`. -/
theorem not_hatHomology (o : sphereCircle.Orientations) (h : Nonempty (hatHomology o ≃+ ZMod 2)) :
    ¬ Nonempty (hatHomology o ≃+ ℤ × ℤ) := fun ⟨e⟩ =>
  have ⟨f⟩ := h
  not_finite_iff_infinite.2 (inferInstanceAs (Infinite (ℤ × ℤ)))
    (Finite.of_equiv (ZMod 2) (f.symm.trans e).toEquiv)

/-- **What a system counts**: the two bigons, `0` or `± 2`, and nothing else.  The hat homology over
the integers is `ℤ²` in the first case and `ℤ/2` in the second. -/
theorem exists_signedCount_eq (o : sphereCircle.Orientations) : ∃ k : ℤ,
    (∀ x y n, signedCount o x y n = open Classical in
      if x = first ∧ y = second ∧ n = 0 then k else 0) ∧
    (k = 0 ∨ k = 2 ∨ k = -2) ∧ (k = 0 ↔ Nonempty (hatHomology o ≃+ ℤ × ℤ)) ∧
      (k ≠ 0 ↔ Nonempty (hatHomology o ≃+ ZMod 2)) := by
  classical
  have hz := inclusion_outerPoint_mem
  obtain ⟨hu, hl⟩ := outerPoint_notMem
  choose O hO hO' using exists_orbit hz
  have hε : ∀ s, ∃ ε : ℤˣ,
      CoherentOrientation.diskSign o (complexPath hz) (theta hz s) (O s) = ε := fun s => by
    rcases hO' s o with e | e
    exacts [⟨1, e⟩, ⟨-1, e⟩]
  choose ε hε using hε
  obtain ⟨h1, h2⟩ := nonempty_hat_equiv hz hu hl o hO hε
  have key : ∀ k : ℤ, (k = 0 → Nonempty (hatHomology o ≃+ ℤ × ℤ)) →
      (k ≠ 0 → Nonempty (hatHomology o ≃+ ZMod 2)) →
      (k = 0 ↔ Nonempty (hatHomology o ≃+ ℤ × ℤ)) ∧
        (k ≠ 0 ↔ Nonempty (hatHomology o ≃+ ZMod 2)) := fun k h0 h0' =>
    ⟨⟨h0, fun h => by_contra fun hk => not_hatHomology o (h0' hk) h⟩, h0',
      fun h hk => not_hatHomology o h (h0 hk)⟩
  refine ⟨ε true + ε false, fun x y n => ?_, ?_, key _ (fun h => h1 fun e => ?_) fun h => h2 ?_⟩
  · by_cases hxy : x = first ∧ y = second
    · obtain ⟨rfl, rfl⟩ := hxy
      refine (count_eq hz hu hl hO _ n).trans ?_
      rw [hε, hε]
      simp
    · rw [if_neg fun h => hxy ⟨h.1, h.2.1⟩]
      exact count_eq_zero hz hxy _ _ n
  all_goals
    rcases Int.units_eq_one_or (ε true) with e | e <;>
      rcases Int.units_eq_one_or (ε false) with e' | e' <;> simp_all

/-- Both cases occur. -/
theorem exists_orientations : (∃ o, Nonempty (hatHomology o ≃+ ℤ × ℤ)) ∧
    ∃ o, Nonempty (hatHomology o ≃+ ZMod 2) :=
  (areEquivalent_iff_nonempty_hat_equiv inclusion_outerPoint_mem outerPoint_notMem.1
    outerPoint_notMem.2).2

/-- The differential of the levels `i ≤ 0` for the system `o`. -/
abbrev differential (o : sphereCircle.Orientations) :
    (sphereCircle.Generator × ↥(Iic (0 : ℤ)) →₀ ℤ) →ₗ[ℤ]
      (sphereCircle.Generator × ↥(Iic (0 : ℤ)) →₀ ℤ) :=
  levelDifferential (signedCount o) (Iic 0)

/-- With these counts the first crossing goes to `k` times the second at its level, and the second
is a cycle. -/
theorem levelDifferential_single {c : sphereCircle.Generator → sphereCircle.Generator → ℤ → ℤ}
    {k : ℤ} (hc : ∀ x y n, c x y n = open Classical in
      if x = first ∧ y = second ∧ n = 0 then k else 0) (i : ↥(Iic (0 : ℤ))) (r : ℤ) :
    levelDifferential c (Iic 0) (Finsupp.single (first, i) r) =
        Finsupp.single (second, i) (r * k) ∧
      levelDifferential c (Iic 0) (Finsupp.single (second, i) r) = 0 := by
  have hne : second ≠ first := (source_ne_target _).symm
  refine ⟨(levelDifferential_single_of_forall c first second i i r fun p hp => ?_).trans ?_,
    levelDifferential_single_of_forall_eq_zero c second i r fun p => ?_⟩
  · rw [hc, if_neg]
    rintro ⟨-, h, h'⟩
    exact hp (Prod.ext h (Subtype.ext (sub_eq_zero.1 h').symm))
  · rw [hc, if_pos ⟨rfl, rfl, sub_self _⟩]
  · rw [hc, if_neg fun h => hne h.1]

/-- **The differential is zero** when the hat homology is `ℤ²`.  When it is `ℤ/2`, the first
crossing goes to `± 2` times the second. -/
theorem differential_cases (o : sphereCircle.Orientations) :
    Nonempty (hatHomology o ≃+ ℤ × ℤ) ∧ differential o = 0 ∨
      Nonempty (hatHomology o ≃+ ZMod 2) ∧ ¬ Nonempty (hatHomology o ≃+ ℤ × ℤ) ∧
        ∃ k : ℤ, (k = 2 ∨ k = -2) ∧ ∀ i r,
          differential o (Finsupp.single (first, i) r) = Finsupp.single (second, i) (r * k) ∧
            differential o (Finsupp.single (second, i) r) = 0 := by
  obtain ⟨k, hk, h, hfree, htors⟩ := exists_signedCount_eq o
  have hd := levelDifferential_single hk
  rcases eq_or_ne k 0 with rfl | hk0
  · refine .inl ⟨hfree.1 rfl, Finsupp.lhom_ext fun p r => ?_⟩
    obtain ⟨y, i⟩ := p
    rcases eq_source_or_eq_target _ y with rfl | rfl
    · rw [(hd i r).1, mul_zero, Finsupp.single_zero, LinearMap.zero_apply]
    · exact (hd i r).2
  · exact .inr ⟨htors.1 hk0, fun h' => hk0 (hfree.2 h'), k, h.resolve_left hk0, hd⟩

/-- The path `J = 0` has no discs. -/
theorem differential_zeroPath (o : sphereCircle.Orientations) :
    levelDifferential (fun x y : sphereCircle.Generator => count SymmetricProductSpace.mk
      (range ∘ sphereCircle.lower) (range ∘ sphereCircle.upper) sphereCircle.basepoint
      (fun _ _ => 0) x.1 y.1
      (fun φ O => CoherentOrientation.diskSign o (x := x) (y := y) (fun _ _ => 0) φ O))
      (Iic 0) = 0 := by
  refine Finsupp.lhom_ext fun p r => ?_
  refine (levelDifferential_single_of_forall_eq_zero _ _ _ _ fun q => ?_).trans rfl
  unfold AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun O hO => ?_
    obtain ⟨u, ⟨hJ, -⟩, -⟩ := hO
    have h1 := hJ.1 0 ⟨le_rfl, zero_le_one⟩ p.1.1 (fun _ => 1)
    exact absurd (congrFun (neg_eq_zero.1 (h1.symm.trans (map_zero 0))) ⟨0, Nat.one_pos⟩)
      one_ne_zero
  · rfl

end FarFloer.TopGeneratorModel

end
