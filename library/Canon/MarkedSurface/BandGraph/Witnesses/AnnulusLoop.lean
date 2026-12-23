/-
The core of the annulus as a loop around a path of triangles, for tests of loop elements.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.AnnulusBand
import Canon.Lemmas.MarkedSurface.BandGraph.LiftedLoop
import Canon.Lemmas.Surface.TriangulationOfSides
import Canon.MarkedSurface.BandGraph.Witnesses.Loops
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The crossing sequence of the core of the annulus

The line of height one half crosses the two arcs once each, and no closed path has fewer
crossings. The same line run through twice, a loop that crosses itself, crosses them twice each.
-/

open Set Manifold Surface Surface.CutExamples Skein.AnnulusTriangles
open scoped Manifold Real

noncomputable section

namespace MarkedSurface.TestLoops

/-- The labelling of the sides of the cut annulus. -/
theorem sides_realisation :
    (⟨_, _, AnnulusModel.realisation.triangulation.side⟩ :
      Σ n m : ℕ, Fin n → Fin 3 → Fin 2 ⊕ Fin m) = ⟨2, 2, AnnulusBand.sides⟩ :=
  rfl

/-- Across the arc `0` and back across the arc `1`. -/
def corePath : CrossingPath AnnulusModel.realisation.triangulation.side 2 := AnnulusBand.band 0

/-- The line of height one half, started in the first triangle. -/
def coreLine (s : ℝ) : Annulus := point !₂[1 / 4 + s, 1 / 2]

/-- The times at which it changes triangle. -/
def coreTimes : Fin 4 → ℝ := ![0, 1 / 4, 3 / 4, 1]

/-- The line in the coordinates of the three triangles. -/
def coreBary (j : Fin 3) (s : ℝ) : Fin 3 → ℝ :=
  ![![1 / 4 - s, 1 / 4 + s, 1 / 2], ![1 / 2, s - 1 / 4, 3 / 4 - s],
    ![5 / 4 - s, s - 3 / 4, 1 / 2]] j

/-- A turn does not change the point. -/
theorem point_sub_one (u v : ℝ) : point !₂[u - 1, v] = point !₂[u, v] := by
  have : Circle.exp (2 * π * (u - 1)) = Circle.exp (2 * π * u) :=
    Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  simp [point, this]

/-- The line is continuous. -/
theorem continuous_coreLine : Continuous coreLine := by
  refine contMDiffOn_point.continuousOn.comp_continuous ?_ fun s => ?_
  · refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun j => ?_)
    fin_cases j <;> simp <;> fun_prop
  · constructor <;> norm_num

/-- The line passes through the triangles of the path. -/
theorem passesThrough_coreLine : corePath.PassesThrough coreLine coreTimes coreBary := by
  refine ⟨continuous_coreLine.continuousOn, ?_, rfl, rfl, fun j => ?_, fun j s hs => ?_, fun j => ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [coreTimes] <;> norm_num
  · refine (continuous_pi fun i => ?_).continuousOn
    fin_cases j <;> fin_cases i <;> simp [coreBary] <;> fun_prop
  · have hpos : ∀ i, 0 < coreBary j s i := by
      intro i
      fin_cases j <;> simp [coreTimes] at hs <;> fin_cases i <;> simp [coreBary] <;> linarith [hs.1, hs.2]
    have hlt : ∀ i, coreBary j s i ≠ 1 := by
      intro i
      fin_cases j <;> simp [coreTimes] at hs <;> fin_cases i <;> simp [coreBary] <;>
        first | (intro e; linarith [hs.1, hs.2]) | norm_num
    have hx : coreBary j s ∈ idealTriangle := mem_idealTriangle_iff.2
      ⟨fun i => (hpos i).le, by fin_cases j <;> simp [coreBary] <;> ring, hlt⟩
    refine ⟨hx, hpos, (AnnulusModel.triangulation_faceMap _ _).trans ?_⟩
    fin_cases j
    · exact congrArg point (by
        simp [squarePoint, coreBary, corePath, AnnulusBand.band, AnnulusBand.faces])
    · exact congrArg point (by
        simp [squarePoint, coreBary, corePath, AnnulusBand.band, AnnulusBand.faces]
        constructor <;> ring)
    · exact (congrArg point (show _ = !₂[1 / 4 + s - 1, 1 / 2] by
        simp [squarePoint, coreBary, corePath, AnnulusBand.band, AnnulusBand.faces]
        ring)).trans (point_sub_one _ _)
  · unfold CrossingPath.OnSide
    fin_cases j <;>
      simp [coreBary, coreTimes, corePath, AnnulusBand.band, AnnulusBand.exits,
        AnnulusBand.entries] <;> norm_num

/-- The points of height one half are those of the middle circle. -/
theorem point_half (u : ℝ) : point !₂[u, 1 / 2] = coreMap (Circle.exp (2 * π * u)) := by
  show ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ _ = ModelChange.equiv _ _ _ _
  refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
  rw [projIcc_of_mem zero_le_one (by norm_num)]
  rfl

/-- The line of height one half is the middle circle. -/
theorem coreLine_image : coreLine '' Icc 0 1 = range coreMap := by
  have key := point_half
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨s, -, rfl⟩
    exact ⟨_, (key _).symm⟩
  · rintro _ ⟨z, rfl⟩
    set v := Complex.arg (z : ℂ) / (2 * π) - 1 / 4
    refine ⟨Int.fract v, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, (key _).trans ?_⟩
    refine congrArg coreMap ?_
    conv_rhs => rw [← Circle.exp_arg z]
    refine Circle.exp_eq_exp.2 ⟨-⌊v⌋, ?_⟩
    rw [← Int.self_sub_floor]
    push_cast
    simp only [v]
    field_simp
    ring

/-- The core runs around the path. -/
theorem runsAround_corePath : corePath.RunsAround core := by
  refine CrossingPath.runsAround_of_curve ⟨⟨two_pos, rfl, ?_⟩, coreLine, coreTimes, coreBary, passesThrough_coreLine,
    ⟨coreLine_image ▸ isEssentialLoopCurve_core, ?_⟩, ?_, ?_, ?_, fun i => ?_⟩
  · intro j j' hj hj'
    obtain rfl : j = 1 := Fin.ext (by simp; omega)
    obtain rfl : j' = 0 := Fin.ext (by simp; omega)
    decide
  · exact congrArg (Quot.mk _) (Subtype.ext coreLine_image)
  · intro a ha b hb e
    obtain ⟨-, m, hm⟩ := eq_of_point_eq (by simp; norm_num) (by simp; norm_num) e
    simp at hm
    have h1 : (m : ℝ) < 1 := by linarith [ha.2, hb.1]
    have h2 : (-1 : ℝ) < m := by linarith [ha.1, hb.2]
    obtain rfl : m = 0 := by
      have : m < 1 := by exact_mod_cast h1
      have : -1 < m := by exact_mod_cast h2
      omega
    simpa using hm
  · simp only [coreLine]
    rw [← point_sub_one (1 / 4 + 1), add_sub_cancel_right, add_zero]
  · funext i
    fin_cases i <;> simp [coreBary] <;> norm_num
  · fin_cases i <;> simp [coreBary]

/-- The path is a crossing sequence of the core. -/
theorem isLoopCrossingSequence_corePath :
    ∃ ζ, core.IsParametrisation ζ ∧ corePath.IsLoopCrossingSequence ζ := by
  obtain ⟨-, ζ, hζ, h⟩ := runsAround_corePath
  exact ⟨ζ, hζ, h, fun _ _ ⟨_, _, h'⟩ => AnnulusBand.two_le sides_realisation h'.1⟩

/-! ### Twice round -/

/-- The middle circle run through `k` times, from the point at a quarter turn, as a closed loop
off the marks. -/
def turned (k : ℕ) : C(Circle, {x : Annulus // x ∉ (↑AnnulusModel.marked : Set Annulus)}) where
  toFun z := ⟨coreMap (z ^ k * Circle.exp (π / 2)), fun h => by
    rcases AnnulusModel.annulusHeight_of_mem_marked h with e | e <;>
      rw [annulusHeight_coreMap] at e <;> norm_num at e⟩
  continuous_toFun := Continuous.subtype_mk (coreMap.continuous.comp (by fun_prop)) _

/-- The loop `turned k` is the line of height one half at `k` times the speed. -/
theorem turned_exp (k : ℕ) (s : ℝ) :
    (turned k (Circle.exp (2 * π * s))).1 = coreLine (k * s) := by
  rw [coreLine, point_half]
  refine congrArg coreMap ?_
  rw [← Circle.exp_nsmul, nsmul_eq_mul, ← Circle.exp_add]
  congr 1
  ring

/-- Across the two arcs in turn, two times over. -/
def twicePath : CrossingPath AnnulusModel.realisation.triangulation.side 4 where
  exists_triangulation := AnnulusModel.realisation.triangulation.exists_side_eq
  face := (![0, 1, 0, 1, 0] : Fin 5 → Fin 2)
  exit := ![1, 0, 1, 0]
  entry := ![2, 2, 2, 2]
  label := ![0, 1, 0, 1]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> simp at h <;> decide

/-- The times at which the line run through twice changes triangle. -/
def twiceTimes : Fin 6 → ℝ := ![0, 1 / 8, 3 / 8, 5 / 8, 7 / 8, 1]

/-- That line in the coordinates of the five triangles. -/
def twiceBary : Fin 5 → ℝ → Fin 3 → ℝ :=
  ![fun s => ![1 / 4 - 2 * s, 1 / 4 + 2 * s, 1 / 2], fun s => ![1 / 2, 2 * s - 1 / 4, 3 / 4 - 2 * s],
    fun s => ![5 / 4 - 2 * s, 2 * s - 3 / 4, 1 / 2], fun s => ![1 / 2, 2 * s - 5 / 4, 7 / 4 - 2 * s],
    fun s => ![9 / 4 - 2 * s, 2 * s - 7 / 4, 1 / 2]]

/-- The middle circle run through twice crosses the arcs four times, in turn. -/
theorem followsLoop_twicePath : twicePath.FollowsLoop (turned 2) := by
  refine CrossingPath.followsLoop_of_passesThrough (t := twiceTimes) (h := twiceBary)
    ⟨by norm_num, rfl, ?_⟩ ⟨?_, ?_, rfl, rfl, fun j => ?_, fun j s hs => ?_, fun j => ?_⟩ ?_
    fun i => ?_
  · intro j j' hj hj'
    obtain rfl : j = 3 := Fin.ext (by simp; omega)
    obtain rfl : j' = 0 := Fin.ext (by simp; omega)
    decide
  · exact (continuous_subtype_val.comp ((turned 2).continuous.comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))).continuousOn
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num [twiceTimes, Matrix.cons_val_two]
  · refine (continuous_pi fun i => ?_).continuousOn
    fin_cases j <;> fin_cases i <;> simp [twiceBary] <;> fun_prop
  · obtain ⟨hs0, hs1⟩ : twiceTimes j.castSucc < s ∧ s < twiceTimes j.succ := hs
    have hpos : ∀ i, 0 < twiceBary j s i := fun i => by
      fin_cases j <;> fin_cases i <;> norm_num [twiceTimes, Matrix.cons_val_two] at hs0 hs1 <;>
        simp [twiceBary] <;> linarith
    have hsum : twiceBary j s 0 + twiceBary j s 1 + twiceBary j s 2 = 1 := by
      fin_cases j <;> simp [twiceBary] <;> ring
    have hx : twiceBary j s ∈ idealTriangle := mem_idealTriangle_iff.2
      ⟨fun i => (hpos i).le, hsum, fun i h => by
        have h0 := hpos 0
        have h1 := hpos 1
        have h2 := hpos 2
        fin_cases i <;> simp at h <;> linarith⟩
    refine ⟨hx, hpos, ?_⟩
    show point (squarePoint ((![0, 1, 0, 1, 0] : Fin 5 → Fin 2) j) (twiceBary j s)) =
      (turned 2 (Circle.exp (2 * π * s))).1
    rw [turned_exp, coreLine]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, 1 / 4 + ((2 : ℕ) : ℝ) * s =
        squarePoint ((![0, 1, 0, 1, 0] : Fin 5 → Fin 2) j) (twiceBary j s) 0 + m := by
      refine ⟨(![0, 0, 1, 1, 2] : Fin 5 → ℤ) j, ?_⟩
      fin_cases j <;> simp [squarePoint, twiceBary] <;> ring
    have hturn : ∀ u v : ℝ, point !₂[u + m, v] = point !₂[u, v] := fun u v => by
      simp only [point]
      refine congrArg _ (Prod.ext (Circle.exp_eq_exp.2 ⟨m, ?_⟩) (by simp))
      simp
      ring
    rw [hm, hturn]
    congr 1
    ext i
    fin_cases j <;> fin_cases i <;> simp [squarePoint, twiceBary] <;> ring
  · unfold CrossingPath.OnSide
    fin_cases j <;> simp [twiceBary, twiceTimes, twicePath,
      show (1 + 2 : Fin 3) = 0 from rfl, show (1 + 1 : Fin 3) = 2 from rfl,
      show (2 + 2 : Fin 3) = 1 from rfl, show (2 + 1 : Fin 3) = 0 from rfl] <;> norm_num
  · funext i
    fin_cases i <;> simp [twiceBary] <;> norm_num
  · fin_cases i <;> simp [twiceBary]

/-- The loop twice round crosses itself. -/
theorem not_injective_turned : ¬ Function.Injective (turned 2) := fun h => by
  have e : turned 2 (Circle.exp (2 * π * 0)) = turned 2 (Circle.exp (2 * π * (1 / 2))) :=
    Subtype.ext (by
      rw [turned_exp, turned_exp]
      simp only [coreLine, mul_zero, add_zero]
      rw [← point_sub_one (1 / 4 + ((2 : ℕ) : ℝ) * (1 / 2))]
      norm_num)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (h e)
  have h1 : (2 * k + 1 : ℝ) = 0 := by
    have := Real.two_pi_pos
    nlinarith
  have h2 : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h1
  omega

/-- The middle circle run through once follows the path across the two arcs. -/
theorem followsLoop_corePath : corePath.FollowsLoop (turned 1) := by
  refine CrossingPath.followsLoop_of_passesThrough (t := coreTimes) (h := coreBary)
    ⟨two_pos, rfl, ?_⟩ ?_ ?_ fun i => ?_
  · intro j j' hj hj'
    obtain rfl : j = 1 := Fin.ext (by simp; omega)
    obtain rfl : j' = 0 := Fin.ext (by simp; omega)
    decide
  · simpa [turned_exp] using passesThrough_coreLine
  · funext i
    fin_cases i <;> simp [coreBary] <;> norm_num
  · fin_cases i <;> simp [coreBary]

/-- The middle circle run through once is simple. -/
theorem injective_turned_one : Function.Injective (turned 1) := fun z w e => by
  have e' : coreMap (z ^ 1 * Circle.exp (π / 2)) = coreMap (w ^ 1 * Circle.exp (π / 2)) :=
    congrArg Subtype.val e
  simpa using congrArg Prod.fst
    ((ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _).injective e')

/-! ### A loop that touches the boundary -/

/-- The height of the loop `touching` over the point `w` of the circle. -/
def touchHeight (w : Circle) : ℝ := max 0 (w : ℂ).re / 2

/-- That height is at most one half. -/
theorem touchHeight_mem (w : Circle) : touchHeight w ∈ Icc (0 : ℝ) (1 / 2) := by
  have := (Complex.re_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w)
  constructor <;> rw [touchHeight] <;> linarith [le_max_left 0 (w : ℂ).re, max_le zero_le_one this]

/-- A point of height at most one half that is not over the marked angle, or not on the boundary,
is not marked. -/
theorem notMem_marked {w : Circle} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2))
    (h : u = 0 → (w : ℂ).re ≤ 0) :
    ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _ (w, projIcc 0 1 zero_le_one u) ∉
      (↑AnnulusModel.marked : Set Annulus) := by
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by norm_num)⟩
  rw [AnnulusModel.coe_marked, projIcc_of_mem zero_le_one hu1]
  rintro (e | e)
  · have e' : ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ (w, ⟨u, hu1⟩) = point !₂[0, 0] := e
    rw [point] at e'
    have e2 := (ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).injective e'
    have hu0 : u = 0 := by simpa using congrArg Subtype.val (congrArg Prod.snd e2)
    have hw : w = 1 := by simpa using congrArg Prod.fst e2
    have h' := h hu0
    simp [hw] at h'
    linarith
  · have e' : ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ (w, ⟨u, hu1⟩) = point !₂[0, 1] := e
    rw [point] at e'
    have e2 := (ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).injective e'
    have hu0 : u = 1 := by simpa using congrArg Subtype.val (congrArg Prod.snd e2)
    linarith [hu.2]

/-- The height vanishes only over the left half of the circle. -/
theorem re_le_of_touchHeight_eq {w : Circle} (h : touchHeight w = 0) : (w : ℂ).re ≤ 0 := by
  rw [touchHeight] at h
  linarith [le_max_right 0 (w : ℂ).re]

/-- The circle pushed down onto the lower boundary circle over its left half, which does not
contain the mark, as a closed loop off the marks. -/
def touching : C(Circle, {x : Annulus // x ∉ (↑AnnulusModel.marked : Set Annulus)}) where
  toFun z := ⟨ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _
      (z * Circle.exp (π / 2), projIcc 0 1 zero_le_one (touchHeight (z * Circle.exp (π / 2)))),
    notMem_marked (touchHeight_mem _) re_le_of_touchHeight_eq⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((ModelChange.homeomorph _ _ _).continuous.comp
      ((continuous_mul_const _).prodMk (continuous_projIcc.comp ?_))) _
    unfold touchHeight
    fun_prop

/-- The pushed circle is freely homotopic to the middle circle. -/
theorem homotopic_turned_touching : (turned 1).Homotopic touching := by
  let height : unitInterval × Circle → ℝ := fun q =>
    (1 - (q.1 : ℝ)) / 2 + q.1 * touchHeight (q.2 * Circle.exp (π / 2))
  have hmem : ∀ q, height q ∈ Icc (0 : ℝ) (1 / 2) := fun q => by
    have h1 := touchHeight_mem (q.2 * Circle.exp (π / 2))
    constructor <;> simp only [height] <;> nlinarith [q.1.2.1, q.1.2.2, h1.1, h1.2]
  have hz : ∀ q, height q = 0 → ((q.2 * Circle.exp (π / 2) : Circle) : ℂ).re ≤ 0 := fun q hq => by
    refine re_le_of_touchHeight_eq ?_
    simp only [height] at hq
    have h1 := touchHeight_mem (q.2 * Circle.exp (π / 2))
    nlinarith [q.1.2.1, q.1.2.2, h1.1, h1.2]
  refine ⟨⟨⟨fun q => ⟨ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _
      (q.2 * Circle.exp (π / 2), projIcc 0 1 zero_le_one (height q)),
    notMem_marked (hmem q) (hz q)⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · refine Continuous.subtype_mk ((ModelChange.homeomorph _ _ _).continuous.comp
      ((continuous_snd.mul continuous_const).prodMk (continuous_projIcc.comp ?_))) _
    simp only [height, touchHeight]
    fun_prop
  · refine Subtype.ext ?_
    show ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _ _ = coreMap (z ^ 1 * _)
    simp [height, coreMap, half]
    exact projIcc_of_mem _ (by norm_num)
  · refine Subtype.ext ?_
    show ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _ _ =
      ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _ _
    simp [height]

/-- A point inside either triangle is off both boundary circles. -/
theorem squarePoint_pos {f : Fin 2} {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) (h : ∀ i, 0 < x i) :
    squarePoint f x ∈ strip ∧ squarePoint f x 0 ∈ Ioo (0 : ℝ) 1 ∧ 0 < squarePoint f x 1 := by
  have hs := (mem_idealTriangle_iff.1 hx).2.1
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  refine ⟨(squarePoint_mem hx.1).2, ?_, ?_⟩
  · fin_cases f <;> constructor <;> simp [squarePoint] <;> linarith
  · fin_cases f <;> simp [squarePoint] <;> linarith

/-- The pushed circle follows no path across the two arcs: it meets the boundary. -/
theorem not_followsLoop_touching : ¬ corePath.FollowsLoop touching := by
  rintro ⟨-, θ, t, h, ⟨-, ht, ht0, htl, -, hin, -⟩, -, -⟩
  -- a time at which the circle is on the boundary, other than the three cuts
  let f : ℝ → ℝ := fun s => Real.cos (θ + 2 * π * s + π / 2)
  have hU : IsOpen ({s : ℝ | f s < 0} ∩ Ioo 0 1) :=
    (isOpen_lt (by fun_prop) continuous_const).inter isOpen_Ioo
  obtain ⟨s₀, hs₀⟩ : ({s : ℝ | f s < 0} ∩ Ioo (0 : ℝ) 1).Nonempty := by
    set a : ℝ := Int.fract ((π / 2 - θ) / (2 * π)) with ha
    have hfa : f a = -1 := by
      have e : θ + 2 * π * a + π / 2 = π + (-⌊(π / 2 - θ) / (2 * π)⌋ : ℤ) * (2 * π) := by
        rw [ha, ← Int.self_sub_floor]
        push_cast
        field_simp
        ring
      simp only [f]
      rw [e, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    have hopen : IsOpen {s : ℝ | f s < 0} := isOpen_lt (by fun_prop) continuous_const
    have hcl : a ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    exact mem_closure_iff.1 hcl _ hopen (show f a < 0 by rw [hfa]; norm_num)
  obtain ⟨s, hs, hcut⟩ : ∃ s ∈ {s : ℝ | f s < 0} ∩ Ioo 0 1, ∀ j, t j ≠ s := by
    obtain ⟨a, b, hab, hsub⟩ := IsOpen.exists_Ioo_subset hU ⟨s₀, hs₀⟩
    obtain ⟨s, hs, hs'⟩ := (Ioo_infinite hab).exists_notMem_finset (Finset.univ.image t)
    exact ⟨s, hsub hs, fun j e => hs' (Finset.mem_image.2 ⟨j, Finset.mem_univ _, e⟩)⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, s ∈ Ioo (t j.castSucc) (t j.succ) := by
    have e0 : t 0 < s := ht0 ▸ hs.2.1
    have e3 : s < t 3 := lt_of_lt_of_eq hs.2.2 htl.symm
    rcases lt_or_gt_of_ne (hcut 1) with h1 | h1
    · rcases lt_or_gt_of_ne (hcut 2) with h2 | h2
      · exact ⟨2, h2, e3⟩
      · exact ⟨1, h1, h2⟩
    · exact ⟨0, e0, h1⟩
  obtain ⟨hx, hpos, e⟩ := hin j s hj
  have e' := congrArg annulusHeight ((AnnulusModel.triangulation_faceMap _ _).symm.trans e)
  have hr : touchHeight (Circle.exp (θ + 2 * π * s) * Circle.exp (π / 2)) = 0 := by
    rw [touchHeight, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      max_eq_left hs.1.le, zero_div]
  obtain ⟨hstrip, -, hy⟩ := squarePoint_pos (f := corePath.face j) hx hpos
  simp only [touching, ContinuousMap.coe_mk, hr] at e'
  rw [show annulusHeight (ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _
      (Circle.exp (θ + 2 * π * s) * Circle.exp (π / 2), projIcc 0 1 zero_le_one 0)) = _ from
      annulusHeight_equiv _, point, annulusHeight_equiv, projIcc_of_mem zero_le_one hstrip,
    projIcc_of_mem zero_le_one ⟨le_refl _, zero_le_one⟩] at e'
  simp at e'
  linarith

/-- The middle circle started on an arc. -/
theorem turned_one_exp_shift (s : ℝ) :
    (turned 1 (Circle.exp (2 * π * (s - 1 / 4)))).1 = point !₂[s, 1 / 2] := by
  rw [turned_exp, coreLine]
  norm_num

end MarkedSurface.TestLoops

end
