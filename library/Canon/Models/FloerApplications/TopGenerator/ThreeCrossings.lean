/-
The complex of a diagram with three crossings for a regular path.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.FloerAnalysis.NICE.ModelPolygon
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.HeegaardFloer.WhitneyPath
import Canon.Models.FurtherTheory.FloerCount.Energy
import Canon.Models.FurtherNotions.KnotFloer.WaveCounts
import Canon.Published2.RegularPath

/-!
# Two discs that end at one crossing

The two waves on the torus cross three times, at `a`, `b`, `c`.  With the upper wave as first family
there is a disc from `a` to `b` over the basepoint and one from `c` to `b` off it.  For the complex
structure these two are regular, and each counts `1` or `-1`.

## Main results

* `FarFloer.ThreeCrossings.isRegular_wavePath`: the path at the complex structure is regular.
* `FarFloer.ThreeCrossings.exists_signedCount_eq`: what a system of orientations counts.
-/

open scoped Manifold ContDiff ENNReal Real
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Duality
open FurtherTheory FurtherTheory.TrefoilDiagram FurtherNotions.KnotFloer
open AnalyticDiagram.integralHomology (count IsCounted)

noncomputable section

namespace FarFloer.ThreeCrossings

/-- The two waves, the upper one as first family. -/
abbrev waves : PointedDiagram := dual diagram

/-- The circles of the first family. -/
abbrev firstCircles : Fin 1 → Set AngleTorus := range ∘ upperCurve

/-- The circles of the second family. -/
abbrev secondCircles : Fin 1 → Set AngleTorus := range ∘ lowerCurve

/-- Data for nearly symmetric structures with the three marked points. -/
def data : AnalyticData waves := dualData exists_analyticData.choose

/-- The crossings `a`, `b`, `c`. -/
def corner (i : Fin 3) : ↥(torus firstCircles ∩ torus secondCircles) :=
  ⟨(gen i).1, (gen i).2.symm⟩

theorem corner_bijective : Function.Bijective corner := by
  refine ⟨fun i j h => gen_bijective.1 (Subtype.ext (congrArg Subtype.val h :)), fun x => ?_⟩
  obtain ⟨i, hi⟩ := gen_bijective.2 ⟨x.1, x.2.symm⟩
  exact ⟨i, Subtype.ext (congrArg Subtype.val hi :)⟩

/-- The classes of discs from one crossing to another. -/
abbrev DiscClass (i j : Fin 3) : Type :=
  WhitneyClass (torus firstCircles) (torus secondCircles) (corner i).1 (corner j).1

/-- There is at most one class between two crossings. -/
theorem subsingleton_discClass (i j : Fin 3) : Subsingleton (DiscClass i j) :=
  have := subsingleton_whitneyClass j i
  (classEquiv (Tα := torus (range ∘ lowerCurve)) (Tβ := torus (range ∘ upperCurve))
    (x := (gen j).1) (y := (gen i).1)).symm.injective.subsingleton

variable {i j : Fin 3}

/-- The index of a class. -/
theorem isMaslovIndex_iff_height (φ : DiscClass i j) (μ : ℤ) :
    IsMaslovIndex firstCircles secondCircles φ μ ↔ μ = height j - height i := by
  obtain ⟨ψ, rfl⟩ := classEquiv.surjective φ
  exact (hasClassMaslovIndex_classEquiv_iff (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
    diagram.isCurveFamily_lower diagram.isCurveFamily_upper diagram.crosses ψ μ).trans
      (isMaslovIndex_iff ψ μ)

/-- The multiplicity of a class at the basepoint. -/
theorem multiplicity_iff_eq (φ : DiscClass i j) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk firstCircles secondCircles wPoint φ n ↔
      n = (![1, 0, 0] : Fin 3 → ℤ) i - ![1, 0, 0] j := by
  obtain ⟨ψ, rfl⟩ := classEquiv.surjective φ
  exact (hasClassMultiplicity_classEquiv_iff ψ n).trans (multiplicity_wPoint_iff ψ n)

/-- The domain of a class is that of the turned class. -/
theorem isDomain_classEquiv_iff {φ : WhitneyClass (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen j).1 (gen i).1} {f : AngleTorus → ℤ} :
    IsDomain firstCircles secondCircles (x := (corner i).1) (y := (corner j).1) (classEquiv φ) f ↔
      IsDomain (range ∘ lowerCurve) (range ∘ upperCurve) φ f := by
  exact forall_congr' fun q => imp_congr (not_congr or_comm) (forall_congr' fun n =>
    iff_congr (hasClassMultiplicity_classEquiv_iff φ n) Iff.rfl)

/-- A bigon seen from its other corner, with the two families interchanged. -/
def turnedModel {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {d : ℕ} {a b : Fin d → Set S} {x y : SymmetricProductSpace S d} (M : NICE.BigonModel a b x y)
    (ha : y ∈ torus a) (hb : y ∈ torus b) : NICE.BigonModel b a y x where
  chart := M.chart
  φ₀ := M.φ₁
  φ₁ := M.φ₀ + 2 * π
  lt := M.lt'
  lt' := by linarith [M.lt]
  mem_torus := hb
  mem_torus' := ha
  rest := M.rest
  rest_notMem := M.rest_notMem
  points_eq := M.points_eq'
  points_eq' := by rw [M.points_eq, NICE.circlePoint_add_two_pi]
  i := M.j
  j := M.i
  side := M.side'
  side' := by rw [NICE.Corners.arc_add_two_pi]; exact M.side
  side_open := M.side_open'
  side_open' := by rw [NICE.Corners.arc_add_two_pi]; exact M.side_open

/-- The bigon model of a lens, from its outer corner to the middle one. -/
theorem exists_turnedLens {s : ℝ} (hs : |s| = 1) (hi : lens s Complex.I = crossing i) :
    ∃ f : AngleTorus → ℤ, IsDomain firstCircles secondCircles (x := (corner i).1)
        (y := (corner 1).1) (classEquiv (lensClass hs hi)) f ∧
      ∃ M : NICE.BigonModel ((Cells.cellPair waves).circles false)
          ((Cells.cellPair waves).circles true) (corner i).1 (corner 1).1,
        (∀ q ∈ (Cells.cellPair waves).off, q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
          ∀ q ∈ (Cells.cellPair waves).off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0 := by
  obtain ⟨f, hf, hf₁, hf₀⟩ := exists_domain_lens hs hi
  obtain ⟨M, hball, hclosed⟩ := exists_lensModel hs hi hf hf₁ hf₀
  refine ⟨f, isDomain_classEquiv_iff.2 hf, turnedModel M (gen i).2.1 (gen i).2.2,
    fun q hq h => hf₁ q (fun h' => hq h'.symm) (hball ▸ h),
    fun q hq h => hf₀ q (fun h' => hq h'.symm) (hclosed ▸ h)⟩

/-- A non-negative domain that is not zero ends at the middle crossing. -/
theorem eq_zero_or_eq_middle {φ : DiscClass i j} {f : AngleTorus → ℤ}
    (hf : IsDomain firstCircles secondCircles φ f)
    (h0 : ∀ q ∈ offCurves firstCircles secondCircles, 0 ≤ f q) :
    (∀ q ∈ offCurves firstCircles secondCircles, f q = 0) ∨ i ≠ 1 ∧ j = 1 := by
  obtain ⟨ψ, rfl⟩ := classEquiv.surjective φ
  have hf' : IsDomain (range ∘ lowerCurve) (range ∘ upperCurve) ψ f :=
    isDomain_classEquiv_iff.1 hf
  obtain ⟨h1, h2, -⟩ := domain_markedPoints hf'
  have h1' := h0 wPoint fun h => mem_offCurves_of_mem_markedPoints (Or.inl rfl) h.symm
  have h2' := h0 zPoint fun h => mem_offCurves_of_mem_markedPoints (Or.inr (Or.inl rfl)) h.symm
  by_cases hij : j = i
  · exact Or.inl fun q hq => domain_eq_zero hf' hij fun h => hq h.symm
  · right
    fin_cases i <;> fin_cases j <;> simp_all

/-- The lens with a given outer corner. -/
theorem exists_lens (hi : i ≠ 1) : ∃ (s : ℝ) (_ : |s| = 1), lens s Complex.I = crossing i := by
  fin_cases i
  · exact ⟨1, abs_one, lens_one_I⟩
  · exact absurd rfl hi
  · exact ⟨-1, by norm_num, lens_neg_one_I⟩

/-- **The path at the complex structure is regular.** -/
theorem isRegular_wavePath : Published2.RegularPath.IsRegular firstCircles secondCircles data.marked
    data.nearDiagonal data.metric wavePath := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hI : data.IsPath wavePath := data.isPath_complexStructurePath
  have ⟨_, hJ, _⟩ := data.exists_isNearlySymmetric
  refine ⟨⟨hI, fun _ _ => ⟨hJ, hI⟩⟩, GenericPaths.isTransverseStripFamily_const_iff.2 ?_⟩
  refine FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs (FloerCount.hasSmoothDiscs data) hp
    hp' ⟨_, hI⟩ fun x y u hu hne => ?_
  obtain ⟨i, rfl⟩ := corner_bijective.2 x
  obtain ⟨j, rfl⟩ := corner_bijective.2 y
  obtain ⟨hw, hol⟩ := hu
  let φ : DiscClass i j := Quot.mk _ ⟨u, hw⟩
  have hm : u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) wavePath (torus firstCircles) (torus secondCircles)
    (corner i).1 (corner j).1 φ := ⟨hI.1, hw, rfl, hol⟩
  obtain ⟨G, hG⟩ := FloerCount.exists_metric_forall_domain_nonneg_and_energy_le waves
  obtain ⟨f, hf, hf0, hc⟩ := (hG data _ hI (corner i) (corner j) φ).1 u hm
  rcases eq_zero_or_eq_middle hf hf0 with h0 | ⟨hi, rfl⟩
  · obtain ⟨z, z', h⟩ := hne
    exact absurd ((hc h0 z).trans (hc h0 z').symm) h
  obtain ⟨s, hs, hsi⟩ := exists_lens hi
  obtain ⟨g, hg, M, hg₁, hg₀⟩ := exists_turnedLens hs hsi
  have := subsingleton_discClass i 1
  rw [Subsingleton.elim φ (classEquiv (lensClass hs hsi))] at hm
  exact (FloerCount.exists_eq_singleton_of_bigonModel data hp hp' (x := corner i) (y := corner 1) hg
    (fun ψ _ => Subsingleton.elim ψ _) M hg₁ hg₀).2 u hm

/-- The classes that are counted. -/
theorem isCounted_iff {n : ℤ} (φ : DiscClass i j) :
    IsCounted SymmetricProductSpace.mk firstCircles secondCircles wPoint φ n ↔
      j = 1 ∧ (i = 0 ∧ n = 1 ∨ i = 2 ∧ n = 0) := by
  have hμ : (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk firstCircles secondCircles φ μ ↔
      μ = 1) ↔ height j - height i = 1 :=
    ⟨fun h => ((isMaslovIndex_iff_height φ 1).1 ((h 1).2 rfl)).symm,
      fun h μ => h ▸ isMaslovIndex_iff_height φ μ⟩
  have hn : (∀ k, HasClassMultiplicity SymmetricProductSpace.mk firstCircles secondCircles wPoint
      φ k ↔ k = n) ↔ n = (![1, 0, 0] : Fin 3 → ℤ) i - ![1, 0, 0] j :=
    ⟨fun h => (multiplicity_iff_eq φ n).1 ((h n).2 rfl), fun h k => h ▸ multiplicity_iff_eq φ k⟩
  refine (and_congr hμ hn).trans ?_
  fin_cases i <;> fin_cases j <;> simp [height]

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
  (o : CoherentOrientation 𝒥 (torus firstCircles) (torus secondCircles))

/-- The signed count of the discs from `x` to `y` with multiplicity `n` for the system `o`. -/
abbrev signedCount (x y : ↥(torus firstCircles ∩ torus secondCircles)) (n : ℤ) : ℤ :=
  count SymmetricProductSpace.mk firstCircles secondCircles wPoint wavePath x.1 y.1
    (fun φ O => o.diskSign (x := x) (y := y) wavePath φ O) n

open Classical in
/-- **What a system of orientations counts**: one disc from each outer crossing to the middle one,
over the basepoint from the first and off it from the last. -/
theorem exists_signedCount_eq (h𝒥 : ∀ K, data.IsPath K → K ∈ 𝒥) :
    ∃ ε : Fin 3 → ℤˣ, ∀ i j n, signedCount o (corner i) (corner j) n =
      if j = 1 ∧ (i = 0 ∧ n = 1 ∨ i = 2 ∧ n = 0) then (ε i : ℤ) else 0 := by
  have hsign : ∀ i : Fin 3, ∃ u : ℤˣ, i ≠ 1 → ∀ φ : DiscClass i 1,
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) wavePath (torus firstCircles)
        (torus secondCircles) (corner i).1 (corner 1).1 φ,
          o.diskSign (x := corner i) (y := corner 1) wavePath φ O = u := fun i => by
    by_cases hi : i = 1
    · exact ⟨1, fun h => absurd hi h⟩
    obtain ⟨s, hs, hsi⟩ := exists_lens hi
    obtain ⟨g, hg, M, hg₁, hg₀⟩ := exists_turnedLens hs hsi
    have := subsingleton_discClass i 1
    have h := FloerCount.finsum_diskSign_eq_one_or_of_bigonModel data (x := corner i)
      (y := corner 1) hg (fun ψ _ => Subsingleton.elim ψ _)
      ((isMaslovIndex_iff_height _ 1).2 (by fin_cases i <;> simp_all [height])) M hg₁ hg₀ h𝒥 o
    obtain ⟨u, hu⟩ := Int.isUnit_iff.2 h
    exact ⟨u, fun _ φ => by rw [Subsingleton.elim φ (classEquiv (lensClass hs hsi))]; exact hu.symm⟩
  choose ε hε using hsign
  refine ⟨ε, fun i j n => ?_⟩
  have hc := isCounted_iff (i := i) (j := j) (n := n)
  unfold signedCount count
  split_ifs with hn h h
  · omega
  · rfl
  · obtain ⟨rfl, hi⟩ := h
    have := subsingleton_discClass i 1
    obtain ⟨s, hs, hsi⟩ := exists_lens (i := i) (by rintro rfl; simp at hi)
    refine (finsum_eq_single _ (classEquiv (lensClass hs hsi) : DiscClass i 1) fun ψ hψ =>
      absurd (Subsingleton.elim ψ _) hψ).trans ?_
    rw [if_pos ((hc _).2 ⟨rfl, hi⟩)]
    exact hε i (by rintro rfl; simp at hi) _
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h' => h ((hc φ).1 h')

/-- There are coherent systems of orientations. -/
theorem nonempty_orientation : Nonempty (CoherentOrientation {J | data.IsPath J}
    (torus firstCircles) (torus secondCircles)) := by
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori waves.isCurveFamily_lower
    waves.isCurveFamily_upper waves.crosses waves.contMDiff_lower waves.contMDiff_upper
  exact Orientation.nonempty_coherentOrientation hF fun J hJ =>
    (FloerCount.isStraightJoining_const data.toNearlySymmetricData hJ 0).tamed 0

/-! ### The complex -/

/-- There is a class between any two crossings. -/
theorem nonempty_discClass (i j : Fin 3) : Nonempty (DiscClass i j) := by
  obtain ⟨φ⟩ := exists_class_from_middle i
  obtain ⟨ψ⟩ := exists_class_from_middle j
  exact ⟨classEquiv ((WhitneyPath.classEquiv (gen j).2 (gen i).2).symm
    ((WhitneyPath.classEquiv (gen 1).2 (gen j).2 ψ).symm.trans
      (WhitneyPath.classEquiv (gen 1).2 (gen i).2 φ)))⟩

/-- All crossings are in one `Spin^c` structure. -/
theorem areInOneSpinClass (x y : ↥(torus firstCircles ∩ torus secondCircles)) :
    AreInOneSpinClass firstCircles secondCircles wPoint x y := by
  obtain ⟨i, rfl⟩ := corner_bijective.2 x
  obtain ⟨j, rfl⟩ := corner_bijective.2 y
  obtain ⟨φ⟩ := nonempty_discClass i j
  exact ⟨φ, _, _, (isMaslovIndex_iff_height φ _).2 rfl, (multiplicity_iff_eq φ _).2 rfl⟩

/-- They are torsion. -/
theorem isTorsionGenerator (x : ↥(torus firstCircles ∩ torus secondCircles)) :
    IsTorsionGenerator firstCircles secondCircles wPoint x := fun φ μ n hμ hn => by
  obtain ⟨i, rfl⟩ := corner_bijective.2 x
  rw [(isMaslovIndex_iff_height φ μ).1 hμ, (multiplicity_iff_eq φ n).1 hn, sub_self, sub_self,
    mul_zero]

/-- The degrees of the crossings `a`, `b`, `c`: zero, one and two. -/
def degree (x : ↥(torus firstCircles ∩ torus secondCircles)) : ℤ :=
  ((Equiv.ofBijective corner corner_bijective).symm x : ℕ)

theorem degree_corner (i : Fin 3) : degree (corner i) = (i : ℕ) :=
  congrArg (fun j : Fin 3 => ((j : ℕ) : ℤ))
    ((Equiv.ofBijective corner corner_bijective).symm_apply_apply i)

/-- They are a lift of the relative grading. -/
theorem isTorsionDegree_degree : IsTorsionDegree firstCircles secondCircles wPoint degree :=
    fun x y _ _ φ μ n hμ hn => by
  obtain ⟨i, rfl⟩ := corner_bijective.2 x
  obtain ⟨j, rfl⟩ := corner_bijective.2 y
  rw [(isMaslovIndex_iff_height φ μ).1 hμ, (multiplicity_iff_eq φ n).1 hn, degree_corner,
    degree_corner]
  fin_cases i <;> fin_cases j <;> simp [height]

/-- **The complex** of the levels `i ≤ 0`: `[a, i]` goes to `[b, i - 1]` and `[c, i]` to `[b, i]`,
up to signs, and `[b, i]` to zero. -/
theorem exists_levelDifferential_eq (h𝒥 : ∀ K, data.IsPath K → K ∈ 𝒥) :
    ∃ ε ε' : ℤˣ, ∀ (l : ↥(Iic (0 : ℤ))) (r : ℤ),
      (∀ m : ↥(Iic (0 : ℤ)), (m : ℤ) = l - 1 → levelDifferential (signedCount o) (Iic 0)
        (Finsupp.single (corner 0, l) r) = Finsupp.single (corner 1, m) (r * ε)) ∧
      levelDifferential (signedCount o) (Iic 0) (Finsupp.single (corner 1, l) r) = 0 ∧
      levelDifferential (signedCount o) (Iic 0) (Finsupp.single (corner 2, l) r) =
        Finsupp.single (corner 1, l) (r * ε') := by
  obtain ⟨ε, hc⟩ := exists_signedCount_eq o h𝒥
  set c := signedCount o
  refine ⟨ε 0, ε 2, fun l r => ?_⟩
  refine ⟨fun m hm =>
      (levelDifferential_single_of_forall c _ (corner 1) l m r fun p hp => ?_).trans ?_,
    levelDifferential_single_of_forall_eq_zero c _ l r fun p => ?_,
    (levelDifferential_single_of_forall c _ (corner 1) l l r fun p hp => ?_).trans ?_⟩
  · obtain ⟨y, k⟩ := p
    obtain ⟨j, rfl⟩ := corner_bijective.2 y
    rw [hc, if_neg]
    rintro ⟨rfl, h | h⟩
    · exact hp (Prod.ext rfl (Subtype.ext (by have := h.2; dsimp only at this ⊢; omega)))
    · exact absurd h.1 (by decide)
  · rw [hc, if_pos ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩]
  · obtain ⟨y, k⟩ := p
    obtain ⟨j, rfl⟩ := corner_bijective.2 y
    exact (hc 1 j _).trans (if_neg (by simp))
  · obtain ⟨y, k⟩ := p
    obtain ⟨j, rfl⟩ := corner_bijective.2 y
    rw [hc, if_neg]
    rintro ⟨rfl, h | h⟩
    · exact absurd h.1 (by decide)
    · exact hp (Prod.ext rfl (Subtype.ext (by have := h.2; dsimp only at this ⊢; omega)))
  · rw [hc, if_pos ⟨rfl, Or.inr ⟨rfl, sub_self _⟩⟩]

end FarFloer.ThreeCrossings

end
