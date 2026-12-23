import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CircleMap
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermMotion
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermTarget
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceSampled
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.TargetTimes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.PushOff
import Canon.Other.Proofs.Lemmas.Knot.Polygon.NodePolygon
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.DirectedMotion
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.LevelLinking
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Totals
import Canon.Other.Proofs.Lemmas.Knot.StripComplex.Core

/-!
# The germ of the carried surface along the link

Two layouts of codes of one link, drawn by their routes: the source `P'` and the target `P`. A
germ is a matching of the components, a schedule of angles on each component of the target and a
change of parameter that sends the visits of the source to the times of the schedule, such that
piecewise affine homeomorphisms of space carry the source link to the target one and, for short
spokes and fine meshes, two strips at the scheduled angles lie in the images of the white and of
the black surface of the source: the companion in the white and the carried strip in the black.

## Main definitions

* `Canon.UnorientedDiagram.Layout.IsValid.Germ`

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.exists_germ`
-/

noncomputable section

open Set Filter Function Real
open scoped Topology RealInnerProductSpace

namespace Canon.UnorientedDiagram.Layout.IsValid

open Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D D' : UnorientedDiagram} {P : D.Layout} {P' : D'.Layout}
  (hP : P.IsValid) (hP' : P'.IsValid) {E E' : LinkDiagram}
  (e : Fin E.numCrossings ≃ Fin D.numCrossings) (r : Fin E.numCrossings → Bool)
  (hedge : ∀ x, slotEquiv e r (E.edge x) = D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x))
  (e' : Fin E'.numCrossings ≃ Fin D'.numCrossings) (r' : Fin E'.numCrossings → Bool)
  (hedge' : ∀ x, slotEquiv e' r' (E'.edge x) =
    D'.edge (slotEquiv (D := E'.toUnorientedDiagram) e' r' x))

/-- A germ from the source `P'` to the target `P`. -/
structure Germ where
  /-- The component of the target of a component of the source. -/
  component : Fin (hP'.routeDrawing e' r' hedge').numPolygons ≃
    Fin (hP.routeDrawing e r hedge).numPolygons
  /-- The place where a component of the source starts. -/
  sourceStart : Fin (hP'.routeDrawing e' r' hedge').numPolygons → ℕ
  /-- The times of the visits of the source, from its start. -/
  sourceTime : Fin (hP'.routeDrawing e' r' hedge').numPolygons → ℕ → ℚ
  /-- The schedule of angles on the target. -/
  schedule : Fin (hP'.routeDrawing e' r' hedge').numPolygons → GermSchedule
  /-- The place where a component of the target starts: an over visit. -/
  targetStart : Fin (hP'.routeDrawing e' r' hedge').numPolygons → ℕ
  /-- The visits of the target, from its start. -/
  visit : Fin (hP'.routeDrawing e' r' hedge').numPolygons → ℕ → ℕ
  /-- The level direction along the target. -/
  dir : Fin (hP'.routeDrawing e' r' hedge').numPolygons → ℝ → Space
  /-- The change of parameter from the source to the target. -/
  time : Fin (hP'.routeDrawing e' r' hedge').numPolygons → ℝ → ℝ
  /-- The lengths of the spokes. -/
  length : Fin (hP'.routeDrawing e' r' hedge').numPolygons → ℝ → ℝ
  /-- Half the smallest mesh that has all corners at even nodes. -/
  mesh : ℕ
  mesh_pos : 0 < mesh
  visitCount_source : ∀ i,
    (schedule i).lastVisit + 1 = (hP'.routeDrawing e' r' hedge').visitCount i
  sourceTime_lt : ∀ i, ∀ l < (schedule i).lastVisit, sourceTime i l < sourceTime i (l + 1)
  sourceTime_visit : ∀ i, ∀ k < (hP'.routeDrawing e' r' hedge').size i,
    (((hP'.routeDrawing e' r' hedge').place i (sourceStart i + k)).2 : ℕ) = 0 ↔
      ∃ l ≤ (schedule i).lastVisit,
        sourceTime i l = k / (hP'.routeDrawing e' r' hedge').size i
  targetTimes : ∀ i, hP.IsTargetTimes e r hedge (component i) (targetStart i) (schedule i)
    (visit i)
  sum_degree : ∑ i, (schedule i).degree = 2 * D.numCrossings
  isLevelDirection : ∀ i, Polygon.IsLevelDirection ((hP.routeDrawing e r hedge).size (component i))
    ((hP.routeDrawing e r hedge).polygon (component i)) (dir i)
  continuous_time : ∀ i, Continuous (time i)
  strictMono_time : ∀ i, StrictMono (time i)
  time_add_one : ∀ i t, time i (t + 1) = time i t + 1
  time_sourceTime : ∀ i, ∀ l ≤ (schedule i).lastVisit,
    time i (sourceTime i l) = (schedule i).z l
  sin_ne_zero : ∀ i, ∀ q : ℚ, Real.sin ((schedule i).carried (time i q)) ≠ 0 ∧
    Real.sin ((schedule i).companion (time i q)) ≠ 0
  continuous_length : ∀ i, Continuous (length i)
  periodic_length : ∀ i, Periodic (length i) 1
  length_pos : ∀ i t, 0 < length i t
  exists_source_node : ∀ N : ℕ, N ≠ 0 → 2 * mesh ∣ N → ∀ i, ∀ j : ℤ,
    ∃ k : ℤ, (2 * k : ℝ) / N = j / (hP'.routeDrawing e' r' hedge').size i
  exists_target_node : ∀ N : ℕ, N ≠ 0 → 2 * mesh ∣ N → ∀ i, ∀ j : ℤ,
    ∃ k : ℤ, time i (2 * k / N) = j / (hP.routeDrawing e r hedge).size (component i)
  carries : ∃ lam₀ > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), 2 * mesh ∣ N →
    let Q := hP.routeDrawing e r hedge
    let Q' := hP'.routeDrawing e' r' hedge'
    let p := sampled N fun i t => Polygon.curve (Q.size (component i)) (Q.polygon (component i))
      (Polygon.uniformTime (Q.size (component i))) (max · 0)
      (time i t + (targetStart i : ℝ) / Q.size (component i))
    let v := fun i t => dir i (time i t + (targetStart i : ℝ) / Q.size (component i))
    let Z := sharedNodes N fun i t => (schedule i).twist (time i t)
    let spokes := stripSpokes N lam (fun i t => levelNormal (v i t)) v
      (fun i t => (schedule i).companion (time i t)) (fun i t => (schedule i).twist (time i t))
      length
    IsStraightComplex (stripTriangles Z) (stripVertices Z p spokes) ∧
    ∃ h : Space ≃ₜ Space, IsPiecewiseAffineOn h univ ∧ IsPiecewiseAffineOn h.symm univ ∧
      (∃ R : ℝ, ∀ x, R < ‖x‖ → h x = x) ∧
      h '' (⋃ i, Polygon.pointSet (Q'.size i) (Q'.polygon i)) =
        ⋃ i, Polygon.pointSet (Q.size i) (Q.polygon i) ∧
      (∀ i, ∀ k : ℤ, h (Polygon.curve (Q'.size i) (Q'.polygon i) (Polygon.uniformTime (Q'.size i))
        (max · 0) ((k : ℝ) / N + (sourceStart i : ℝ) / Q'.size i)) = p i k) ∧
      ∀ (c t : Bool) x,
        convexHull ℝ (stripVertices Z p spokes '' (stripTriangle Z c t x : Set (StripVertex Z))) ⊆
          h '' ⋃ q, P'.regionSpace (bif c then P'.blackSquare q else P'.whiteSquare q)

/-- A node of a mesh whose size is divided by twice `b` at each whole multiple of `1 / b`. -/
private theorem exists_even_node {b N : ℕ} (hb : 0 < b) (hN : N ≠ 0) (h : 2 * b ∣ N) (x : ℤ) :
    ∃ l : ℤ, (2 * l : ℝ) / N = (x : ℝ) / b := by
  obtain ⟨w, rfl⟩ := h
  have hw : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun e => hN (by simp [e])
  have hb' : (b : ℝ) ≠ 0 := by positivity
  refine ⟨x * w, ?_⟩
  push_cast
  field_simp [hw]

/-- A change of parameter of one component: the visits of the source go to the times of the
schedule, no rational time goes to one at which a strip is level, and a mesh of a whole number of
parts goes through all corners. -/
private theorem exists_timeChange {i : Fin (hP.routeDrawing e r hedge).numPolygons} {start : ℕ}
    {S : GermSchedule} {vt : ℕ → ℕ} (hT : hP.IsTargetTimes e r hedge i start S vt) (z' : ℕ → ℚ)
    (hz' : ∀ l ≤ S.lastVisit, z' l ∈ Ioo (0 : ℚ) 1)
    (hz'm : ∀ l < S.lastVisit, z' l < z' (l + 1)) :
    ∃ (χ : ℝ → ℝ) (b : ℕ), Continuous χ ∧ StrictMono χ ∧ (∀ x, χ (x + 1) = χ x + 1) ∧
      (∃ ε > 0, ∃ C, ∀ x y, x ≤ y → ε * (y - x) ≤ χ y - χ x ∧ χ y - χ x ≤ C * (y - x)) ∧
      (∀ l ≤ S.lastVisit, χ (z' l) = S.z l) ∧
      (∀ q : ℚ, Real.sin (S.carried (χ q)) ≠ 0 ∧ Real.sin (S.companion (χ q)) ≠ 0) ∧
      0 < b ∧ ∀ j : ℤ, ∃ x : ℤ, χ ((x : ℝ) / b) = j / (hP.routeDrawing e r hedge).size i := by
  classical
  set m := (hP.routeDrawing e r hedge).size i
  have hm : 0 < m := LinkDiagram.PathDrawing.size_pos _ _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  choose z hz using hT.rat_z
  obtain ⟨x₁, x₂, x₃, h₁, h₂, h₃⟩ := hT.rat_twist
  obtain ⟨A, hA, hAcover⟩ := S.exists_levelTimes (fun l _ => ⟨z l, hz l⟩) ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
    ⟨x₃, h₃⟩ fun j _ => let ⟨x, y, hx, hy⟩ := hT.rat_edge j; ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  set R : Finset ℚ := (Finset.range m).image fun j : ℕ => (j : ℚ) / m
  have hlt1 : ∀ l ≤ S.lastVisit, S.z l < 1 := fun l hl => by
    linarith [(S.z_mem hl).2, S.twistStart_lt, S.twistEnd_lt, S.close_lt_one]
  -- the level times are in open flat steps
  have hgap : ∀ y ∈ A, ∃ c : ℕ, c + 1 ≤ m ∧
      ((c : ℝ) / m < (y : ℝ) ∧ (y : ℝ) < (c + 1 : ℕ) / m) := by
    intro y hy
    have hlast : vt (2 * S.halfEdges + 2) = m := hT.vt_last
    have hstep := hT.vt_lt
    have hmono : Monotone vt :=
      monotone_nat_of_le_succ fun l => ((Nat.le_add_right _ 2).trans_lt (hstep l)).le
    have h2 : ∀ l ≤ 2 * S.halfEdges + 1, vt l + 2 ≤ m := fun l hl => by
      have := hmono (show l + 1 ≤ 2 * S.halfEdges + 2 by omega)
      have := hstep l
      omega
    rcases (hA y hy).2.2 with h | ⟨j, hj, h⟩
    · refine ⟨1, by have := h2 0 (Nat.zero_le _); omega, ?_, ?_⟩
      · push_cast; exact hT.first_edge.1.trans h.1
      · push_cast; exact h.2.trans hT.first_edge.2
    · refine ⟨vt (j + 1) + 1, by have := h2 (j + 1) (by omega); omega, ?_, ?_⟩
      · exact (hT.later_edge j hj).1.trans h.1
      · exact h.2.trans (hT.later_edge j hj).2
  have havoid : ∀ y ∈ A, ∀ c : ℤ, y + c ∉ R ∧ ∀ l ≤ S.lastVisit, y + c ≠ z l := by
    intro y hy c
    obtain ⟨b, hb, hb1, hb2⟩ := hgap y hy
    constructor
    · intro hR
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hR
      have hy' : (y : ℝ) * m = ((j : ℤ) - c * m : ℤ) := by
        have h' : ((j : ℚ) / m : ℚ) - c = y := by rw [hj]; ring
        rw [← h']
        push_cast
        rw [sub_mul, div_mul_cancel₀ _ hm'.ne']
      rw [div_lt_iff₀ hm', hy'] at hb1
      rw [lt_div_iff₀ hm', hy'] at hb2
      have h1 : (b : ℤ) < (j : ℤ) - c * m := by exact_mod_cast hb1
      have h2 : (j : ℤ) - c * m < (b : ℤ) + 1 := by exact_mod_cast hb2
      omega
    · intro l hl hyz
      have e : (y : ℝ) + c = S.z l := by rw [← hz, ← hyz]; push_cast; rfl
      have hy01 : (y : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt (by positivity) hb1, hb2.trans_le (by
          rw [div_le_one hm']; exact_mod_cast hb)⟩
      have hz0 := (S.z_mem hl).1
      have hc : c = 0 := by
        have h1 : (-1 : ℝ) < c := by linarith [hy01.2]
        have h2 : (c : ℝ) < 1 := by linarith [hy01.1, hlt1 l hl]
        have h1' : -1 < c := by exact_mod_cast h1
        have h2' : c < 1 := by exact_mod_cast h2
        omega
      rw [hc, Int.cast_zero, add_zero] at e
      obtain ⟨s1, s2⟩ := S.sin_carried_visit hl
      rcases (hA y hy).2.1 with h | h <;> rw [e] at h <;> linarith
  obtain ⟨χ, hχ, hχm, hχp, hslope, hχz, hχR, hχA⟩ := exists_circleMap_through
    (n := S.lastVisit) z' z hz' hz'm
    (fun l hl => by
      have := S.z_lt l hl
      rw [← hz, ← hz] at this
      exact_mod_cast this)
    (by
      have : S.z S.lastVisit < S.z 0 + 1 := by
        linarith [hlt1 _ le_rfl, (S.z_mem (Nat.zero_le S.lastVisit)).1]
      rw [← hz, ← hz] at this
      exact_mod_cast this)
    R A havoid
  choose pre hpre using hχR
  refine ⟨χ, ∏ j : R, (pre j.1 j.2).den, hχ, hχm, hχp, hslope,
    fun l hl => by rw [hχz l hl, hz], fun q => ⟨fun h0 => ?_, fun h0 => ?_⟩,
    Finset.prod_pos fun j _ => Rat.den_pos _, fun j => ?_⟩
  · obtain ⟨y, hy, c, hc⟩ := hAcover _ (.inl h0)
    exact hχA q y hy c hc
  · obtain ⟨y, hy, c, hc⟩ := hAcover _ (.inr h0)
    exact hχA q y hy c hc
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = j % m :=
    ⟨(j % m).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))⟩
  have hcm : c < m := by
    have := Int.emod_lt_of_pos j (show (0 : ℤ) < m by exact_mod_cast hm)
    omega
  have hR : (c : ℚ) / m ∈ R := Finset.mem_image.2 ⟨c, Finset.mem_range.2 hcm, rfl⟩
  set q := pre _ hR
  obtain ⟨u, hu⟩ : q.den ∣ ∏ x : R, (pre x.1 x.2).den :=
    Finset.dvd_prod_of_mem (fun x : R => (pre x.1 x.2).den) (Finset.mem_univ (⟨_, hR⟩ : R))
  have hu0 : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun e => by
    rw [e, mul_zero] at hu
    exact (Finset.prod_pos fun x _ => Rat.den_pos _).ne' hu
  refine ⟨(q.num + j / m * q.den) * u, ?_⟩
  rw [hu]
  push_cast
  rw [mul_div_mul_right _ _ hu0, add_div, mul_div_assoc, div_self (by positivity), mul_one,
    ← Rat.cast_def, add_intCast_of_add_one hχp, mul_one, hpre _ hR]
  have e : (j : ℝ) = c + (m : ℝ) * (j / m : ℤ) := by
    exact_mod_cast show j = c + (m : ℤ) * (j / m) by rw [hc, Int.emod_add_mul_ediv]
  rw [e]
  push_cast
  field_simp

/-- **The germ of the carried surface exists.** -/
theorem exists_germ {L : Link} (hEL : E.Represents L) (hEL' : E'.Represents L)
    (hE0 : E.numFreeCircles = 0) (hE0' : E'.numFreeCircles = 0) (halt : D.IsAlternating)
    (halt' : D'.IsAlternating) (hn : E.numCrossings = E'.numCrossings)
    (hw : E.writhe = E'.writhe) :
    Nonempty (Germ hP hP' e r hedge e' r' hedge') := by
  classical
  set Q := hP.routeDrawing e r hedge
  set Q' := hP'.routeDrawing e' r' hedge'
  obtain ⟨a, v', β, ρ, ℓ, k, z', hv', hsrc, lam₁, hlam₁, hg⟩ :=
    hP'.exists_sourceSampled e' r' hedge' halt'
  choose ha hk hkv hz' hz'm hvis hβ hβp hρ hℓ hℓp hℓpos using hsrc
  choose v hv using Q.exists_isLevelDirection
  obtain ⟨σ, H₀, V₀, hH₀, hs0, hd0, hs1, hd1⟩ :=
    Q'.exists_isDirectedMotion Q hEL' hEL hE0' hE0 hv' hv
  -- the degrees
  obtain ⟨S', hS'⟩ := hP'.exists_isQuarterTurning_surface e' r' hedge' halt' true
  obtain ⟨S₀, hS₀⟩ := hP.exists_isQuarterTurning_surface e r hedge halt true
  obtain ⟨d, hd, hdsum⟩ := Q'.exists_slopeGap Q hE0' hE0 σ hS'.even_visitCount
    hS₀.even_visitCount hn hw
    (by rw [← hEL.totalLinkingNumber_eq, ← hEL'.totalLinkingNumber_eq])
  -- the times of the target
  choose ts S vt hSd hSn hT using fun i =>
    hP.exists_targetTimes e r hedge halt (σ i) (d i) (2 * k i - 1)
  -- the changes of parameter
  have hlast : ∀ i, (S i).lastVisit = 2 * k i - 1 := hSn
  choose χ b hχ hχm hχp hslope hχz hsin hb hcorner using fun i =>
    exists_timeChange hP e r hedge (hT i) (z' i) (fun l hl => (hz' i l (hlast i ▸ hl)).1)
      (fun l hl => hz'm i l (hlast i ▸ hl))
  -- the meshes
  let mesh : ℕ := ∏ i, Q'.size i * b i
  have hmesh : 0 < mesh := Finset.prod_pos fun i _ => Nat.mul_pos (Q'.size_pos i) (hb i)
  have hdvd : ∀ i, Q'.size i * b i ∣ mesh := fun i =>
    Finset.dvd_prod_of_mem (fun i => Q'.size i * b i) (Finset.mem_univ i)
  have hsn : ∀ N : ℕ, N ≠ 0 → 2 * mesh ∣ N → ∀ i, ∀ j : ℤ,
      ∃ l : ℤ, (2 * l : ℝ) / N = j / Q'.size i := fun N hN hdiv i j =>
    exists_even_node (Q'.size_pos i) hN
      ((mul_dvd_mul_left 2 ((dvd_mul_right _ _).trans (hdvd i))).trans hdiv) j
  have htn : ∀ N : ℕ, N ≠ 0 → 2 * mesh ∣ N → ∀ i, ∀ j : ℤ,
      ∃ l : ℤ, χ i (2 * l / N) = j / Q.size (σ i) := by
    intro N hN hdiv i j
    obtain ⟨x, hx⟩ := hcorner i j
    obtain ⟨l, hl⟩ := exists_even_node (hb i) hN
      ((mul_dvd_mul_left 2 ((dvd_mul_left _ _).trans (hdvd i))).trans hdiv) x
    exact ⟨l, hl ▸ hx⟩
  -- the motion, read from the starts and ending in the changed parameters
  let a' : Fin Q'.numPolygons → ℝ := fun i => (a i : ℝ) / Q'.size i
  let b' : Fin Q'.numPolygons → ℝ := fun i => (ts i : ℝ) / Q.size (σ i)
  let γ : Fin Q'.numPolygons → ℝ → Space := fun i => Polygon.curve (Q.size (σ i))
    (Q.polygon (σ i)) (Polygon.uniformTime (Q.size (σ i))) (max · 0)
  obtain ⟨H, V, hmot, hH0, hV0, hH1, hV1⟩ := hH₀.exists_reparametrised a'
    (χ := fun i t => χ i t + b' i) (fun i => (hχ i).add continuous_const)
    (fun i x => by simp only [hχp]; ring)
    (fun i => by simpa only [add_sub_add_right_eq_sub] using hslope i)
  simp only [hs0, hd0, hs1, hd1] at hH0 hV0 hH1 hV1
  have hrest : IsDirectedMotion (fun _ => γ) fun _ i => v (σ i) := by
    have := hH₀.comp_time (a := fun _ => 1) continuous_const
      fun _ _ => right_mem_Icc.2 zero_le_one
    rw [hs1, hd1] at this
    exact this
  -- the carried strips
  let kF : Fin Q'.numPolygons → ℤ := fun i =>
    (((S i).lastVisit + 1) + ((S i).halfEdges + 1) : ℕ) - ((S i).degree : ℤ)
  have hper : ∀ i, Periodic (fun x => γ i (x + b' i)) 1 := fun i x => by
    simp only [γ, add_right_comm x 1 (b' i), Polygon.curve_periodic _ _]
  have hfin : ∀ i, Continuous (γ i) := fun i =>
    (hrest.continuous i).comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  obtain ⟨hZ, lam₂, hlam₂, hcar⟩ := exists_eventually_complexCarries_germ hmot
    (fun i t => by simp [hV0, (hv' i).level])
    hβ (k := fun i => (k i : ℤ)) (fun i t => by simp [hβp i t]) (ρ := ρ)
    (n := fun i => (S i).lastVisit) (z' := fun i l => (z' i l : ℝ))
    (fun i => by rw [hlast i]; exact hρ i) hℓ hℓp hℓpos
    (K₀ := fun i => Q'.selfWrithe i + k i)
    (fun i => by
      simpa [hH0, hV0, a'] using Q'.exists_loopLinking_angleField hE0' i (hv' i) (a' i) (β i)
        (k i : ℤ) (hβ i) (fun t => by simp [hβp i t]))
    (Q := fun i x => γ i (x + b' i)) (v := fun i x => v (σ i) (x + b' i))
    (F := fun i => (S i).companion) (T := fun i => (S i).twist) (χ := χ)
    (K := fun i => Q.selfWrithe (σ i)) (kF := kF) (z := fun i => (S i).z)
    (fun i => (hfin i).comp (continuous_id.add continuous_const)) hper
    (fun i s t e => (hrest.shift b').injective 0 (left_mem_Icc.2 zero_le_one) i i s t e |>.2)
    (fun i => by
      obtain ⟨c, hc, r, hr, h⟩ := (hrest.shift b').exists_abs
      exact ⟨c, hc, r, hr, h 0 (left_mem_Icc.2 zero_le_one) i⟩)
    (fun i => ((hv (σ i)).continuous).comp (continuous_id.add continuous_const))
    (fun i x => by simp only [add_right_comm x 1 (b' i), (hv (σ i)).periodic _])
    (fun i t => (hv (σ i)).norm_eq _) (fun i t => (hv (σ i)).level _)
    (fun i θ c hθ hθp =>
      Q.exists_loopLinking_angleField hE0 (σ i) (hv (σ i)) (b' i) θ c hθ hθp)
    (fun i => (S i).isTwistLift_twist) (fun i => (S i).z_lt)
    (fun i => (S i).continuous_companion) (fun i => (S i).companion_add_one) hχ hχm hχp
    (fun i l hl => by
      obtain ⟨h1, h2⟩ := (hz' i l (hlast i ▸ hl)).1
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
    (fun i l hl => by exact_mod_cast hz'm i l (hlast i ▸ hl))
    hχz hH1 hV1
    (fun i => by
      have h1 : 2 * ((S i).halfEdges + 1) = Q.visitCount (σ i) := (hT i).visitCount
      have h2 := hd i
      have h3 : 2 * k i = Q'.visitCount i := hkv i
      simp only [kF, hSd i, hlast i, Nat.sub_add_cancel (show 1 ≤ 2 * k i by have := hk i; omega)]
      push_cast
      omega)
  refine ⟨{
    component := σ, sourceStart := a, sourceTime := z', schedule := S, targetStart := ts,
    visit := vt, dir := fun i => v (σ i), time := χ, length := ℓ, mesh := mesh,
    mesh_pos := hmesh,
    visitCount_source := fun i => by rw [hlast i, ← hkv i]; have := hk i; omega,
    sourceTime_lt := fun i l hl => hz'm i l (hlast i ▸ hl),
    sourceTime_visit := fun i => by rw [hlast i]; exact hvis i,
    targetTimes := hT,
    sum_degree := ?_,
    isLevelDirection := fun i => hv (σ i),
    continuous_time := hχ, strictMono_time := hχm, time_add_one := hχp,
    time_sourceTime := hχz,
    sin_ne_zero := hsin,
    continuous_length := hℓ, periodic_length := hℓp, length_pos := hℓpos,
    exists_source_node := hsn, exists_target_node := htn,
    carries := ⟨min lam₁ lam₂, lt_min hlam₁ hlam₂, fun lam hl => ?_⟩ }⟩
  · rw [Finset.sum_congr rfl fun i _ => hSd i, hdsum, ← hn]
    congr 1
    exact Fintype.card_fin E.numCrossings ▸ (Fintype.card_congr e).trans (Fintype.card_fin _)
  filter_upwards [hg lam ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩,
    hcar lam ⟨hl.1, hl.2.trans_le (min_le_right _ _)⟩] with N h1 h2 hN hdiv
  have hN0 : N ≠ 0 := NeZero.ne N
  obtain ⟨g, hgpa, hgpa', ⟨Rg, hRg⟩, hgfix, hghull⟩ :=
    h1 hN fun i => (mul_dvd_mul_left 2 ((dvd_mul_right _ _).trans (hdvd i))).trans hdiv
  obtain ⟨hstraight, G, hG, hG', ⟨RG, hRG⟩, hΓ⟩ :=
    h2 hN (even_iff_two_dvd.2 ((dvd_mul_right 2 mesh).trans hdiv)) fun i l hl => by
      obtain ⟨j, hj⟩ := (hz' i l (hlast i ▸ hl)).2
      obtain ⟨c, hc⟩ := hsn N hN0 hdiv i j
      refine ⟨c, ?_⟩
      rw [hj, hc]
      push_cast
      rfl
  rw [hZ N]
  have hper' : ∀ i, Periodic (fun t => γ i (χ i t + b' i)) 1 := fun i t => by
    simp only [hχp]
    simpa using hper i (χ i t)
  have hperS : ∀ i, Periodic (fun t => Polygon.curve (Q'.size i) (Q'.polygon i)
      (Polygon.uniformTime (Q'.size i)) (max · 0) (t + a' i)) 1 := fun i t => by
    simp only [add_right_comm t 1 (a' i), Polygon.curve_periodic _ _]
  have hchord := apply_chordPolygon_of_strips (G := G) hperS hper' (fun σ hσ w hw hw1 => by
    simpa [hH0, hV0, a'] using hΓ σ hσ w hw hw1)
  have htim : ∀ i, Polygon.IsTimed (Q'.size i) (Q'.polygon i) (Polygon.uniformTime (Q'.size i)) :=
    fun i => Polygon.isTimed_uniformTime (Q'.size_pos i) (Q'.isEmbedded_polygon i).closed
  have htim' : ∀ i, Polygon.IsTimed (Q.size (σ i)) (Q.polygon (σ i))
      (Polygon.uniformTime (Q.size (σ i))) :=
    fun i => Polygon.isTimed_uniformTime (Q.size_pos _) (Q.isEmbedded_polygon _).closed
  have hrS : ∀ i, range (chordPolygon N fun t => Polygon.curve (Q'.size i) (Q'.polygon i)
      (Polygon.uniformTime (Q'.size i)) (max · 0) (t + a' i)) =
      Polygon.pointSet (Q'.size i) (Q'.polygon i) := fun i =>
    Polygon.range_chordPolygon_comp (χ := fun t => t + a' i) (htim i)
      (continuous_id.add continuous_const) (fun x y h => by simpa using h)
      (fun x => add_right_comm x 1 _) hN0 fun j => by
        obtain ⟨c, hc⟩ := hsn N hN0 hdiv i (j - a i)
        refine ⟨2 * c, ?_⟩
        push_cast
        rw [hc]
        push_cast
        simp only [a', sub_div, sub_add_cancel]
  have hrT : ∀ i, range (chordPolygon N fun t => γ i (χ i t + b' i)) =
      Polygon.pointSet (Q.size (σ i)) (Q.polygon (σ i)) := fun i =>
    Polygon.range_chordPolygon_comp (χ := fun t => χ i t + b' i) (htim' i)
      ((hχ i).add continuous_const) (fun x y h => by simpa using hχm i h)
      (fun x => by simp only [hχp]; ring) hN0 fun j => by
        obtain ⟨c, hc⟩ := htn N hN0 hdiv i (j - ts i)
        refine ⟨2 * c, ?_⟩
        push_cast
        rw [hc]
        push_cast
        simp only [b', sub_div, sub_add_cancel]
  refine ⟨hstraight, g.trans G, hG.comp hgpa (mapsTo_univ _ _),
    hgpa'.comp hG' (mapsTo_univ _ _), ⟨max Rg RG, fun x hx => ?_⟩, ?_, fun i c => ?_,
    fun c t x => ?_⟩
  · show G (g x) = x
    rw [hRg x ((le_max_left _ _).trans_lt hx), hRG x ((le_max_right _ _).trans_lt hx)]
  · show (G ∘ g) '' _ = _
    rw [image_comp, EqOn.image_eq (f₂ := id) hgfix, image_id, image_iUnion,
      ← σ.surjective.iUnion_comp]
    refine iUnion_congr fun i => ?_
    rw [← hrS i, ← hrT i, ← range_comp]
    exact congrArg range (funext fun s => hchord i s)
  · have hnd : ∀ δ : ℝ → Space, chordPolygon N δ ((c : ℝ) / N) = δ (c / N) := fun δ => by
      simpa using chordPolygon_eq hN0 δ c (a := 0) (left_mem_Icc.2 zero_le_one)
    have := hchord i ((c : ℝ) / N)
    rw [hnd, hnd] at this
    show G (g _) = _
    rw [hgfix _ (mem_iUnion.2 ⟨i, ?_⟩)]
    · exact this
    · rw [← Polygon.range_curve_max_uniformTime (htim i)]
      exact mem_range_self _
  · show _ ⊆ (G ∘ g) '' _
    rw [image_comp]
    rw [← image_convexHull_of_linear (G := G)
      (fun w hw hw1 => hΓ _ (Finset.mem_image.2 ⟨(c, t, x), Finset.mem_univ _, rfl⟩) w hw hw1)]
    refine image_mono ?_
    simpa [hH0, hV0, a'] using hghull c t x

end Canon.UnorientedDiagram.Layout.IsValid
