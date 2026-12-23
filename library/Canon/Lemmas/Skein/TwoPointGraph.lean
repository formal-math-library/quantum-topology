/-
A banded graph of two loops and two marked points in the plane without two points.
-/
import Canon.Lemmas.Skein.LollipopTwoGraph
import Canon.Topology.DeformationRetract

/-!
# Two loops with a marked point beside each

The middle of the rectangle without two holes is cut into five slices, the second and fourth
being trivalent vertices, and each of these carries a tooth: a strip up to a univalent vertex.
So two loops are joined by a path of three edges with a leaf at each inner vertex, and the plane
without two points retracts by deformation onto this graph, as a vertical stretching carries the
rectangle without the holes onto it.

## Main results

* `Topology.IsDeformationRetract.image`: deformation retracts are carried by homeomorphisms.
* `Skein.TwoPointGraph.graph`: the banded graph.
* `Skein.TwoPointGraph.isDeformationRetract_support`: the plane without two points retracts onto
  it.
-/

open scoped Manifold ContDiff
open Set Skein.TwicePuncturedPlane
open Skein.RingGraph (sign)
open Skein.LollipopTwoGraph (cell loopPlane loopPlane_apply one_le_loop image_height)

noncomputable section

/-- A homeomorphism carries a deformation retract to a deformation retract. -/
theorem Topology.IsDeformationRetract.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} (hA : Topology.IsDeformationRetract A) (h : X ≃ₜ Y) :
    Topology.IsDeformationRetract (h '' A) := by
  obtain ⟨r, hr, ⟨H⟩⟩ := hA
  refine ⟨(h : C(X, Y)).comp (r.comp (h.symm : C(Y, X))), fun y => mem_image_of_mem h (hr _),
    ⟨{ toFun := fun p => h (H (p.1, h.symm p.2))
       continuous_toFun := by fun_prop
       map_zero_left := fun y => by simp
       map_one_left := fun y => by simp
       prop' := fun t y hy => ?_ }⟩⟩
  obtain ⟨x, hx, rfl⟩ := hy
  show h (H (t, h.symm (h x))) = h x
  rw [h.symm_apply_apply]
  exact congrArg h (H.eq_fst t hx)

namespace Skein.TwoPointGraph

/-- The rectangle of the parameters of a strip. -/
abbrev rect : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1

/-- A bounded reparametrisation of the unit interval. -/
def unitStep (t : ℝ) : ℝ := RingGraph.radius (2 * t - 1) - 3 / 2

/-- The reparametrisation fixes the ends. -/
theorem unitStep_zero_one : unitStep 0 = 0 ∧ unitStep 1 = 1 := by
  constructor <;>
    norm_num [unitStep, RingGraph.radius, Real.arctan_neg, Real.arctan_one] <;> field_simp <;> ring

/-- The reparametrisation stays between `-1/2` and `3/2`. -/
theorem unitStep_mem (t : ℝ) : -1 / 2 < unitStep t ∧ unitStep t < 3 / 2 := by
  obtain ⟨h₁, h₂⟩ := RingGraph.radius_mem_Ioo (2 * t - 1)
  rw [unitStep]; constructor <;> linarith

/-- The reparametrisation increases strictly. -/
theorem unitStep_strictMono : StrictMono unitStep := fun a b h => by
  have := RingGraph.radius_strictMono (show 2 * a - 1 < 2 * b - 1 by linarith)
  rw [unitStep, unitStep]; linarith

/-- The reparametrisation carries the unit interval to itself. -/
theorem unitStep_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : unitStep t ∈ Icc (0 : ℝ) 1 :=
  ⟨unitStep_zero_one.1 ▸ unitStep_strictMono.monotone ht.1,
    unitStep_zero_one.2 ▸ unitStep_strictMono.monotone ht.2⟩

/-- Every point of the unit interval is a value of the reparametrisation there. -/
theorem exists_unitStep_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, unitStep t = u := by
  obtain ⟨r, hr, hru⟩ : u + 3 / 2 ∈ RingGraph.radius '' Icc (-1) 1 := by
    rw [RingGraph.image_radius]; constructor <;> linarith [hu.1, hu.2]
  exact ⟨(r + 1) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩,
    by rw [unitStep, show 2 * ((r + 1) / 2) - 1 = r by ring, hru]; ring⟩

/-- A slice of the middle, beginning at `a`, in the plane. -/
def slice (a : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (a + unitStep q.1 / 5) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
    (3 * (1 + q.2) / 2) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))

/-- The middle of a tooth: `±1/5`. -/
def toothMiddle (b : Bool) : ℝ := sign b / 5

/-- The strip of a tooth in the plane, narrowing as it goes up. -/
def stub (b : Bool) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (toothMiddle b + q.2 * (2 - unitStep q.1) / 40) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
    (3 + unitStep q.1) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))

/-- The coordinates on a slice. -/
theorem slice_apply (a : ℝ) (q : ℝ × ℝ) :
    slice a q 0 = a + unitStep q.1 / 5 ∧ slice a q 1 = 3 * (1 + q.2) / 2 := by
  simp [slice]

/-- The coordinates on a stub. -/
theorem stub_apply (b : Bool) (q : ℝ × ℝ) :
    stub b q 0 = toothMiddle b + q.2 * (2 - unitStep q.1) / 40 ∧
      stub b q 1 = 3 + unitStep q.1 := by
  simp [stub]

/-- The strips in the plane: two loops, three slices and two stubs. -/
def stripPlane : Fin 7 → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)
  | 0 => loopPlane false
  | 1 => loopPlane true
  | 2 => slice (-1 / 2)
  | 3 => slice (-1 / 10)
  | 4 => slice (3 / 10)
  | 5 => stub false
  | 6 => stub true

/-- The strips avoid the two centres. -/
theorem stripPlane_mem_region (e : Fin 7) (q : ℝ × ℝ) : stripPlane e q ∈ region := by
  obtain ⟨hu, hu'⟩ := unitStep_mem q.1
  have hslice : ∀ a : ℝ, -1 / 2 ≤ a → a ≤ 3 / 10 → slice a q ∈ region := fun a h₁ h₂ => by
    refine mem_region_iff.2 ⟨fun he => ?_, fun he => ?_⟩ <;>
      · have := (slice_apply a q).1
        rw [he] at this
        simp [TwicePuncturedPlane.centre] at this
        linarith
  have hstub : ∀ b, stub b q ∈ region := fun b => by
    refine mem_region_iff.2 ⟨fun he => ?_, fun he => ?_⟩ <;>
      · have := (stub_apply b q).2
        rw [he] at this
        simp [TwicePuncturedPlane.centre] at this
        linarith
  fin_cases e
  · exact (LollipopTwoGraph.loopStrip false q).2
  · exact (LollipopTwoGraph.loopStrip true q).2
  · exact hslice _ le_rfl (by norm_num)
  · exact hslice _ (by norm_num) (by norm_num)
  · exact hslice _ (by norm_num) le_rfl
  · exact hstub false
  · exact hstub true

/-- The strips in the plane without two points. -/
def strip (e : Fin 7) (q : ℝ × ℝ) : region := ⟨stripPlane e q, stripPlane_mem_region e q⟩

/-- The strips are smooth. -/
theorem contMDiff_strip (e : Fin 7) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (strip e) := by
  have hr : ContDiff ℝ ∞ unitStep :=
    ((contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub contDiff_const
  have hslice : ∀ a, ContDiff ℝ ∞ (slice a) := fun a => by unfold slice; fun_prop
  have hstub : ∀ b, ContDiff ℝ ∞ (stub b) := fun b => by unfold stub; fun_prop
  have hloop : ∀ b, ContDiff ℝ ∞ (loopPlane b) := fun b => by
    unfold loopPlane LollipopTwoGraph.height; fun_prop
  have h : ContDiff ℝ ∞ (stripPlane e) := by
    fin_cases e
    · exact hloop _
    · exact hloop _
    · exact hslice _
    · exact hslice _
    · exact hslice _
    · exact hstub _
    · exact hstub _
  exact fun q => (ContMDiffWithinAt.subtypeVal_comp_iff region (strip e) univ q).1 (h.contMDiff q)

/-- The reparametrisation has a nonzero derivative. -/
theorem hasDerivAt_unitStep (t : ℝ) : ∃ d ≠ 0, HasDerivAt unitStep d t := by
  have hr : HasDerivAt RingGraph.radius (2 / Real.pi * (1 / (1 + (2 * t - 1) ^ 2)))
      (2 * t - 1) := ((Real.hasDerivAt_arctan _).const_mul (2 / Real.pi)).const_add 2
  exact ⟨_, by positivity,
    (hr.comp t (((hasDerivAt_id t).const_mul 2).sub_const 1)).sub_const (3 / 2)⟩

/-- The strips are immersed. -/
theorem mfderivWithin_strip_injective (e : Fin 7) :
    ∀ q ∈ rect, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (strip e) rect q) := by
  intro q hq
  obtain ⟨d, hd, hφ⟩ := hasDerivAt_unitStep q.1
  have hp := hφ.comp_hasFDerivAt q (hasFDerivAt_fst (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hs := hasFDerivAt_snd (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)
  have hslice : ∀ a, Function.Injective (fderiv ℝ (slice a) q) := fun a => by
    have hder : fderiv ℝ (slice a) q = _ :=
      ((((hp.mul_const (5 : ℝ)⁻¹).const_add a).smul_const
        (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      ((((hs.const_add (1 : ℝ)).const_mul 3).mul_const (2 : ℝ)⁻¹).smul_const
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))).fderiv
    rw [hder]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
    have e₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
    simp [hd] at e₀ e₁
    exact Prod.ext e₀ e₁
  have hstub : ∀ b, Function.Injective (fderiv ℝ (stub b) q) := fun b => by
    have hder : fderiv ℝ (stub b) q = _ :=
      ((((hs.mul (hp.const_sub 2)).mul_const (40 : ℝ)⁻¹).const_add (toothMiddle b)).smul_const
        (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      ((hp.const_add 3).smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) |>.fderiv
    rw [hder]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
    have e₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
    simp [hd] at e₀ e₁
    have : 2 - unitStep q.1 ≠ 0 := by linarith [(unitStep_mem q.1).2]
    simp [e₁, this] at e₀
    exact Prod.ext e₁ e₀
  have hloops : ∀ b, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (LollipopTwoGraph.loopStrip b) rect q) := fun b =>
    LollipopTwoGraph.mfderivWithin_loopStrip_injective b q hq
  fin_cases e
  · exact hloops false
  · exact hloops true
  all_goals
    refine LollipopTwoGraph.mfderivWithin_injective_of_val (contMDiff_strip _) hq ?_
  · exact hslice _
  · exact hslice _
  · exact hslice _
  · exact hstub _
  · exact hstub _

/-- On the square a slice is a box. -/
theorem slice_mem {a : ℝ} {q : ℝ × ℝ} (hq : q ∈ rect) :
    a ≤ slice a q 0 ∧ slice a q 0 ≤ a + 1 / 5 ∧ 0 ≤ slice a q 1 ∧ slice a q 1 ≤ 3 := by
  obtain ⟨h₁, h₂⟩ := unitStep_mem_Icc hq.1
  rw [(slice_apply a q).1, (slice_apply a q).2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hq.2.1, hq.2.2]

/-- On the square a stub lies in its tooth, below its tip. -/
theorem stub_mem {b : Bool} {q : ℝ × ℝ} (hq : q ∈ rect) :
    3 ≤ stub b q 1 ∧ stub b q 1 ≤ 4 ∧ stub b q 1 + 40 * |stub b q 0 - toothMiddle b| ≤ 5 := by
  obtain ⟨h₁, h₂⟩ := unitStep_mem_Icc hq.1
  have hs : |q.2| ≤ 1 := abs_le.2 hq.2
  rw [(stub_apply b q).1, (stub_apply b q).2, add_sub_cancel_left, abs_div, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 - unitStep q.1 by linarith), abs_of_pos (show (0 : ℝ) <
        40 by norm_num)]
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [abs_nonneg q.2]

/-- A slice is injective on the square. -/
theorem slice_injOn (a : ℝ) : InjOn (slice a) rect := fun q _ q' _ h => by
  have h₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  simp only [(slice_apply a q).1, (slice_apply a q').1] at h₀
  simp only [(slice_apply a q).2, (slice_apply a q').2] at h₁
  exact Prod.ext (unitStep_strictMono.injective (by linarith)) (by linarith)

/-- A stub is injective on the square. -/
theorem stub_injOn (b : Bool) : InjOn (stub b) rect := fun q _ q' _ h => by
  have h₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  simp only [(stub_apply b q).1, (stub_apply b q').1] at h₀
  simp only [(stub_apply b q).2, (stub_apply b q').2] at h₁
  have ht := unitStep_strictMono.injective (add_left_cancel h₁)
  rw [ht] at h₀
  have hne : 2 - unitStep q'.1 ≠ 0 := by linarith [(unitStep_mem q'.1).2]
  exact Prod.ext ht (mul_right_cancel₀ hne (by linarith))

/-- A trivalent vertex in the middle. -/
def mid (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if b then LadderGraph.box (1 / 10) (3 / 10) 0 3 else LadderGraph.box (-3 / 10) (-1 / 10) 0 3

/-- The upper part of a tooth, a univalent vertex. -/
def tip (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 4 ≤ x 1 ∧ x 1 + 40 * |x 0 - toothMiddle b| ≤ 5}

/-- The discs in the plane: two cells over the holes, two middle boxes and two tips. -/
def discPlane : Fin 6 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => cell false
  | 1 => cell true
  | 2 => mid false
  | 3 => mid true
  | 4 => tip false
  | 5 => tip true

/-- The ends of the edges. -/
def ends : Fin 7 → Bool → Fin 6
  | 0, _ => 0
  | 1, _ => 1
  | 2, b => if b then 2 else 0
  | 3, b => if b then 3 else 2
  | 4, b => if b then 1 else 3
  | 5, b => if b then 4 else 2
  | 6, b => if b then 5 else 3

/-- A tip is a closed disc. -/
theorem tip_homeomorph (b : Bool) :
    Nonempty (tip b ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := PiLp.continuous_apply 2 _ 1
  have hsub : tip b ⊆ LadderGraph.box (toothMiddle b - 1 / 40) (toothMiddle b + 1 / 40) 4 5 :=
    fun x hx => by
      have h := abs_le.1 (show |x 0 - toothMiddle b| ≤ 1 / 40 by linarith [hx.1, hx.2])
      exact ⟨⟨by linarith, by linarith⟩, hx.1,
        by linarith [hx.2, abs_nonneg (x 0 - toothMiddle b)]⟩
  have hclosed : IsClosed (tip b) :=
    (isClosed_le continuous_const hc1).inter
      (isClosed_le (hc1.add (continuous_const.mul (hc0.sub continuous_const).abs)) continuous_const)
  have hcomp : IsCompact (tip b) :=
    (LadderGraph.isCompact_box _ _ _ _).of_isClosed_subset hclosed hsub
  have hconv : Convex ℝ (tip b) := by
    intro x hx y hy a c ha hc hac
    simp only [tip, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, ?_⟩
    have h := abs_add_le (a * (x 0 - toothMiddle b)) (c * (y 0 - toothMiddle b))
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc] at h
    rw [show a * x 0 + c * y 0 - toothMiddle b =
        a * (x 0 - toothMiddle b) + c * (y 0 - toothMiddle b) by
      linear_combination toothMiddle b * hac]
    nlinarith
  have hint : (interior (tip b)).Nonempty :=
    ⟨!₂[toothMiddle b, 17 / 4], mem_interior.2
      ⟨{x | 4 < x 1 ∧ x 1 + 40 * |x 0 - toothMiddle b| < 5}, fun x hx => ⟨hx.1.le, hx.2.le⟩,
        (isOpen_lt continuous_const hc1).inter (isOpen_lt (hc1.add (continuous_const.mul
          (hc0.sub continuous_const).abs)) continuous_const), by norm_num⟩⟩
  obtain ⟨e, -, hcl, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hcomp.isBounded
  rw [hclosed.closure_eq] at hcl
  exact ⟨(e.image _).trans (Homeomorph.setCongr hcl)⟩

/-- The discs lie in the plane without two points and are closed discs. -/
theorem discPlane_spec (v : Fin 6) : discPlane v ⊆ region ∧
    Nonempty (discPlane v ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hmid : ∀ b, mid b ⊆ region := fun b x hx => by
    refine mem_region_iff.2 ⟨fun he => ?_, fun he => ?_⟩ <;> subst he <;> cases b <;>
      simp [mid, LadderGraph.box, TwicePuncturedPlane.centre] at hx <;> norm_num at hx
  have htip : ∀ b, tip b ⊆ region := fun b x hx => by
    refine mem_region_iff.2 ⟨fun he => ?_, fun he => ?_⟩ <;> subst he <;>
      · have := hx.1
        simp [TwicePuncturedPlane.centre] at this
        linarith
  fin_cases v
  · exact ⟨LollipopTwoGraph.cell_subset_region _, LollipopTwoGraph.cell_homeomorph _⟩
  · exact ⟨LollipopTwoGraph.cell_subset_region _, LollipopTwoGraph.cell_homeomorph _⟩
  · exact ⟨hmid false, LadderGraph.box_homeomorph (by norm_num) (by norm_num)⟩
  · exact ⟨hmid true, LadderGraph.box_homeomorph (by norm_num) (by norm_num)⟩
  · exact ⟨htip _, tip_homeomorph _⟩
  · exact ⟨htip _, tip_homeomorph _⟩

/-- Where a point of a strip lies in a disc, it is at an end of the strip there. -/
theorem end_of_mem_disc {e : Fin 7} {v : Fin 6} {q : ℝ × ℝ} (hq : q ∈ rect)
    (h : stripPlane e q ∈ discPlane v) :
    ∃ b : Bool, ends e b = v ∧ q.1 = if b then 1 else 0 := by
  have hzero : unitStep q.1 = 0 → q.1 = 0 := fun h0 =>
    unitStep_strictMono.injective (h0.trans unitStep_zero_one.1.symm)
  have hone : unitStep q.1 = 1 → q.1 = 1 := fun h1 =>
    unitStep_strictMono.injective (h1.trans unitStep_zero_one.2.symm)
  obtain ⟨u₀, u₁⟩ := unitStep_mem_Icc hq.1
  by_cases hloop : e = 0 ∨ e = 1
  · obtain ⟨c, rfl, hce⟩ : ∃ c : Bool, e = (if c then 1 else 0) ∧
        stripPlane e q = loopPlane c q := by
      rcases hloop with rfl | rfl
      · exact ⟨false, rfl, rfl⟩
      · exact ⟨true, rfl, rfl⟩
    rw [hce] at h
    obtain ⟨hc₁, hc₂⟩ := one_le_loop c hq
    obtain ⟨hy₁, hy₂⟩ := image_height ▸ mem_image_of_mem LollipopTwoGraph.height hq.2
    rw [← (loopPlane_apply c q).2] at hy₁ hy₂
    have hcell : ∀ d, loopPlane c q ∈ cell d → c = d ∧ ∃ b : Bool, q.1 = if b then 1 else 0 := by
      intro d hd
      have hx : LollipopTwoGraph.loopStrip c q ∈ LollipopTwoGraph.loopStrip c '' rect ∩
          ((↑) ⁻¹' cell d) := ⟨mem_image_of_mem _ hq, hd⟩
      rw [LollipopTwoGraph.loop_inter_cell] at hx
      obtain ⟨rfl, b, s, hs, hbs⟩ := hx
      have := (LollipopTwoGraph.strip_eq (e := if c then 1 else 0) (e' := if c then 1 else 0)
        (q := (if b then 1 else 0, s)) ⟨by cases b <;> simp, hs⟩ hq
        (by cases c <;> exact hbs)).2
      exact ⟨rfl, b, by rw [← this]⟩
    fin_cases v
    · obtain ⟨rfl, b, hb⟩ := hcell false h
      exact ⟨b, rfl, hb⟩
    · obtain ⟨rfl, b, hb⟩ := hcell true h
      exact ⟨b, rfl, hb⟩
    all_goals
      cases c <;>
        simp [discPlane, mid, tip, LadderGraph.box, sign] at h hc₁ hc₂ <;>
        linarith [h.1]
  · have hx₀ : ∀ a, slice a q 0 = a + unitStep q.1 / 5 := fun a => (slice_apply a q).1
    have hy₀ : ∀ a, 0 ≤ slice a q 1 ∧ slice a q 1 ≤ 3 := fun a => (slice_mem hq).2.2
    have hs₁ : ∀ b, stub b q 1 = 3 + unitStep q.1 := fun b => (stub_apply b q).2
    have hs₀ : ∀ b, |stub b q 0 - toothMiddle b| ≤ 1 / 20 := fun b => by
      have := stub_mem (b := b) hq
      linarith [this.1, this.2.2]
    have hgap : ∀ b c, b ≠ c → 4 ≤ stub b q 1 ∧
        stub b q 1 + 40 * |stub b q 0 - toothMiddle c| ≤ 5 → False := fun b c hbc hh => by
      have h₁ := abs_le.1 (hs₀ b)
      have h₂ := abs_le.1 (show |stub b q 0 - toothMiddle c| ≤ 1 / 40 by linarith [hh.1, hh.2])
      cases b <;> cases c <;> simp [toothMiddle, sign] at hbc h₁ h₂ <;> linarith
    fin_cases e <;> simp at hloop <;> fin_cases v <;>
      simp [stripPlane, discPlane, mid, tip, cell, LadderGraph.box, sign, ends] at h ⊢ <;>
      first
        | (apply hzero; linarith [h.1.1, h.1.2, hx₀ (-1 / 2), hx₀ (-1 / 10), hx₀ (3 / 10)])
        | (apply hone; linarith [h.1.1, h.1.2, hx₀ (-1 / 2), hx₀ (-1 / 10), hx₀ (3 / 10)])
        | (apply hzero; linarith [h.2.2, hs₁ false, hs₁ true])
        | (apply hone; linarith [h.1, hs₁ false, hs₁ true])
        | linarith [h.1.1, h.1.2, hx₀ (-1 / 2), hx₀ (-1 / 10), hx₀ (3 / 10)]
        | linarith [h.1, (hy₀ (-1 / 2)).2, (hy₀ (-1 / 10)).2, (hy₀ (3 / 10)).2]
        | (have := abs_le.1 (hs₀ false); have := abs_le.1 (hs₀ true)
           simp [toothMiddle, sign] at *
           linarith [h.1.1, h.1.2])
        | exact hgap false true (by simp) h
        | exact hgap true false (by simp) h

/-- The ends of a strip lie in the discs of their vertices. -/
theorem end_mem_disc (e : Fin 7) (b : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    stripPlane e (if b then 1 else 0, s) ∈ discPlane (ends e b) := by
  obtain ⟨h0, h1⟩ := unitStep_zero_one
  have ha : |s| ≤ 1 := abs_le.2 hs
  have hloop : ∀ c, loopPlane c (if b then 1 else 0, s) ∈ cell c := fun c => by
    have hx : LollipopTwoGraph.loopStrip c (if b then 1 else 0, s) ∈
        {x | c = c ∧ ∃ e : Bool, ∃ s' ∈ Icc (-1 : ℝ) 1,
          LollipopTwoGraph.loopStrip c (if e then 1 else 0, s') = x} := ⟨rfl, b, s, hs, rfl⟩
    rw [← LollipopTwoGraph.loop_inter_cell] at hx
    exact hx.2
  fin_cases e
  · exact hloop false
  · exact hloop true
  all_goals
    cases b <;>
      simp [stripPlane, slice, stub, toothMiddle, ends, discPlane, mid, tip, cell, LadderGraph.box,
        sign, LollipopTwoGraph.tent, h0, h1, abs_div, abs_mul] <;>
      norm_num <;>
      (repeat' constructor) <;> linarith [hs.1, hs.2]

/-- Two points of strips are equal only with equal edges and parameters. -/
theorem strip_eq {e e' : Fin 7} {q q' : ℝ × ℝ} (hq : q ∈ rect) (hq' : q' ∈ rect)
    (h : stripPlane e q = stripPlane e' q') : e = e' ∧ q = q' := by
  have hl : ∀ {c}, loopPlane c q = loopPlane c q' → q = q' := fun {c} hc =>
    (LollipopTwoGraph.strip_eq (e := if c then 1 else 0) (e' := if c then 1 else 0) hq hq'
      (by cases c <;> exact Subtype.ext hc)).2
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  have bound : ∀ {p : ℝ × ℝ}, p ∈ rect →
      (-5 ≤ loopPlane false p 0 ∧ loopPlane false p 0 ≤ -1) ∧
      (1 ≤ loopPlane true p 0 ∧ loopPlane true p 0 ≤ 5) ∧
      (loopPlane false p 1 ≤ 1 ∧ loopPlane true p 1 ≤ 1) ∧
      (stub false p 0 ∈ Icc (-1 / 4 : ℝ) (-3 / 20) ∧ 3 ≤ stub false p 1) ∧
      (stub true p 0 ∈ Icc (3 / 20 : ℝ) (1 / 4) ∧ 3 ≤ stub true p 1) := fun {p} hp => by
    have a₁ := one_le_loop false hp
    have a₂ := one_le_loop true hp
    have hy := (image_height ▸ mem_image_of_mem LollipopTwoGraph.height hp.2).2
    have b₁ := stub_mem (b := false) hp
    have b₂ := stub_mem (b := true) hp
    have c₁ := abs_le.1 (show |stub false p 0 - toothMiddle false| ≤ 1 / 20 by linarith)
    have c₂ := abs_le.1 (show |stub true p 0 - toothMiddle true| ≤ 1 / 20 by linarith)
    simp [toothMiddle, sign] at a₁ a₂ c₁ c₂
    rw [(loopPlane_apply false p).2, (loopPlane_apply true p).2]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨hy, hy⟩,
      ⟨⟨by linarith, by linarith⟩, b₁.1⟩, ⟨by linarith, by linarith⟩, b₂.1⟩
  obtain ⟨⟨l₁, l₂⟩, ⟨r₁, r₂⟩, ⟨y₁, y₂⟩, ⟨⟨s₁, s₂⟩, s₃⟩, ⟨t₁, t₂⟩, t₃⟩ := bound hq
  obtain ⟨⟨l₁', l₂'⟩, ⟨r₁', r₂'⟩, ⟨y₁', y₂'⟩, ⟨⟨s₁', s₂'⟩, s₃'⟩, ⟨t₁', t₂'⟩, t₃'⟩ := bound hq'
  obtain ⟨m₁, m₂, -, -⟩ := slice_mem (a := (-1 / 2 : ℝ)) hq
  obtain ⟨n₁, n₂, -, -⟩ := slice_mem (a := (-1 / 10 : ℝ)) hq
  obtain ⟨o₁, o₂, -, -⟩ := slice_mem (a := (3 / 10 : ℝ)) hq
  obtain ⟨m₁', m₂', -, -⟩ := slice_mem (a := (-1 / 2 : ℝ)) hq'
  obtain ⟨n₁', n₂', -, -⟩ := slice_mem (a := (-1 / 10 : ℝ)) hq'
  obtain ⟨o₁', o₂', -, -⟩ := slice_mem (a := (3 / 10 : ℝ)) hq'
  fin_cases e <;> fin_cases e' <;> simp only [stripPlane] at h h0 h1 <;>
    first
      | linarith
      | exact ⟨rfl, hl h⟩
      | exact ⟨rfl, slice_injOn _ hq hq' h⟩
      | exact ⟨rfl, stub_injOn _ hq hq' h⟩

/-- The banded graph: two loops, a path of three edges between them, and two stubs. -/
def graph : StripGraph region 6 7 where
  ends := ends
  disc v := (↑) ⁻¹' discPlane v
  strip := strip
  valence_le := by decide
  disc_homeomorph v := by
    obtain ⟨hr, ⟨e⟩⟩ := discPlane_spec v
    have hr' : discPlane v ⊆ range ((↑) : region → EuclideanSpace ℝ (Fin 2)) :=
      fun x hx => ⟨⟨x, hr hx⟩, rfl⟩
    exact ⟨((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (image_preimage_eq_of_subset hr'))).trans e⟩
  disjoint_disc v w h := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have ht : ∀ b, x.1 ∈ tip b → |x.1 0 - toothMiddle b| ≤ 1 / 40 := fun b hb => by
      linarith [hb.1, hb.2]
    fin_cases v <;> fin_cases w <;> simp at h <;>
      simp [discPlane, mid, cell, LadderGraph.box, sign] at hx hx' <;>
      first
        | linarith [hx.1.1, hx.1.2, hx'.1.1, hx'.1.2]
        | linarith [hx.2.2, hx'.1]
        | linarith [hx'.2.2, hx.1]
        | (have := abs_le.1 (ht _ hx); have := abs_le.1 (ht _ hx')
           simp [toothMiddle, sign] at *
           linarith)
  contMDiffOn_strip e := (contMDiff_strip e).contMDiffOn
  mfderivWithin_strip_injective := mfderivWithin_strip_injective
  strip_injective _ _ _ hq _ hq' h := strip_eq hq hq' (congrArg Subtype.val h)
  strip_inter_disc e v := by
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      obtain ⟨b, hb, hq1⟩ := end_of_mem_disc hq hx
      exact ⟨b, hb, q.2, hq.2, by rw [← hq1]⟩
    · rintro ⟨b, rfl, s, hs, rfl⟩
      exact ⟨mem_image_of_mem _ ⟨by cases b <;> simp, hs⟩, end_mem_disc e b hs⟩

/-- The extra height over a point: the two teeth. -/
def bump (u : ℝ) : ℝ :=
  max 0 (2 - 40 * |u - toothMiddle false|) + max 0 (2 - 40 * |u - toothMiddle true|)

/-- The extra height is not negative. -/
theorem bump_nonneg (u : ℝ) : 0 ≤ bump u := add_nonneg (le_max_left _ _) (le_max_left _ _)

/-- The vertical stretching of the plane which raises the teeth. -/
def stretch : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0, x 1 + max (x 1 - 2) 0 * bump (x 0)]
  invFun x := !₂[x 0, x 1 - max (x 1 - 2) 0 * (bump (x 0) / (1 + bump (x 0)))]
  left_inv x := by
    have hk := bump_nonneg (x 0)
    ext i
    fin_cases i
    · simp
    · rcases le_total (x 1) 2 with h | h
      · simp [max_eq_right (show x 1 - 2 ≤ 0 by linarith)]
      · have : 2 ≤ x 1 + (x 1 - 2) * bump (x 0) := by nlinarith
        simp [max_eq_left (show 0 ≤ x 1 - 2 by linarith),
          max_eq_left (show 0 ≤ x 1 + (x 1 - 2) * bump (x 0) - 2 by linarith)]
        field_simp
        ring
  right_inv x := by
    have hk := bump_nonneg (x 0)
    ext i
    fin_cases i
    · simp
    · rcases le_total (x 1) 2 with h | h
      · simp [max_eq_right (show x 1 - 2 ≤ 0 by linarith)]
      · have e : x 1 - (x 1 - 2) * (bump (x 0) / (1 + bump (x 0))) - 2 =
            (x 1 - 2) / (1 + bump (x 0)) := by field_simp; ring
        simp [max_eq_left (show 0 ≤ x 1 - 2 by linarith), e,
          max_eq_left (div_nonneg (show 0 ≤ x 1 - 2 by linarith) (show 0 ≤ 1 +
              bump (x 0) by linarith))]
        field_simp
        ring
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [bump] <;> fun_prop
  continuous_invFun := by
    have hb : Continuous bump := by unfold bump; fun_prop
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simp; fun_prop
    · simp
      refine ((PiLp.continuous_apply 2 _ 1)).sub (Continuous.mul (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_))
      linarith [bump_nonneg (x 0)]

/-- The stretching fixes what is below the height `2`. -/
theorem stretch_of_le {x : EuclideanSpace ℝ (Fin 2)} (h : x 1 ≤ 2) : stretch x = x := by
  ext i; fin_cases i <;> simp [stretch, max_eq_right (show x 1 - 2 ≤ 0 by linarith)]

/-- The stretching carries the plane without two points to itself. -/
theorem stretch_mem_iff (x : EuclideanSpace ℝ (Fin 2)) : stretch x ∈ region ↔ x ∈ region := by
  have h : ∀ b, stretch x = centre b ↔ x = centre b := fun b => by
    conv_lhs => rhs; rw [← stretch_of_le (x := centre b) (by norm_num [TwicePuncturedPlane.centre])]
    exact stretch.injective.eq_iff
  simp only [mem_region_iff, ne_eq, h]

/-- A tooth. -/
def tooth (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 3 ≤ x 1 ∧ x 1 + 40 * |x 0 - toothMiddle b| ≤ 5}

/-- The extra height exceeds `0` only over the teeth, where it is their height. -/
theorem bump_eq {u : ℝ} :
    (∀ b, 40 * |u - toothMiddle b| ≤ 2 → bump u = 2 - 40 * |u - toothMiddle b|) ∧
      (0 < bump u → ∃ b, 40 * |u - toothMiddle b| ≤ 2) := by
  refine ⟨fun b hb => ?_, fun hu => ?_⟩
  · have h := abs_le.1 (show |u - toothMiddle b| ≤ 1 / 20 by linarith)
    have hother : ∀ c, c ≠ b → 2 - 40 * |u - toothMiddle c| ≤ 0 := fun c hc => by
      have : 1 / 20 ≤ |u - toothMiddle c| := by
        cases b <;> cases c <;> simp [toothMiddle, sign] at hc h ⊢ <;>
          first
            | exact le_abs.2 (Or.inl (by linarith))
            | exact le_abs.2 (Or.inr (by linarith))
      linarith
    cases b
    · rw [bump, max_eq_right (show 0 ≤ 2 - 40 * |u - toothMiddle false| by linarith),
        max_eq_left (hother true (by simp)), add_zero]
    · rw [bump, max_eq_left (hother false (by simp)),
        max_eq_right (show 0 ≤ 2 - 40 * |u - toothMiddle true| by linarith), zero_add]
  · by_contra! hn
    rw [bump, max_eq_left (by linarith [hn false]), max_eq_left (by linarith [hn true])] at hu
    simp at hu

/-- The stretched rectangle without the holes is that rectangle with the two teeth. -/
theorem image_stretch_holed : stretch '' holed = holed ∪ (tooth false ∪ tooth true) := by
  have hhole : ∀ {b} {x : EuclideanSpace ℝ (Fin 2)}, x ∈ hole b → x 1 < 2 := fun {b x} hx => by
    have h := ((mem_hole_iff b x).1 hx).2
    linarith [abs_nonneg (x 0 - if b then (3 : ℝ) else -3)]
  have hs0 : ∀ x, stretch x 0 = x 0 := fun x => by simp [stretch]
  have hs1 : ∀ x, stretch x 1 = x 1 + max (x 1 - 2) 0 * bump (x 0) := fun x => by simp [stretch]
  ext z
  constructor
  · rintro ⟨x, ⟨⟨hx0, hy0, hy3⟩, hh⟩, rfl⟩
    by_cases hy : x 1 ≤ 2
    · rw [stretch_of_le hy]; exact Or.inl ⟨⟨hx0, hy0, hy3⟩, hh⟩
    push Not at hy
    have hz := hs1 x
    rw [max_eq_left (show 0 ≤ x 1 - 2 by linarith)] at hz
    have hzy : x 1 ≤ stretch x 1 := by nlinarith [bump_nonneg (x 0)]
    by_cases h3 : stretch x 1 ≤ 3
    · refine Or.inl ⟨⟨(hs0 x).symm ▸ hx0, by linarith, h3⟩, ?_⟩
      rintro (h | h) <;> linarith [hhole h]
    push Not at h3
    have hpos : 0 < bump (x 0) := by
      rcases (bump_nonneg (x 0)).eq_or_lt with h | h
      · rw [← h] at hz; linarith
      · exact h
    obtain ⟨b, hb⟩ := bump_eq.2 hpos
    have hmem : stretch x ∈ tooth b := by
      refine ⟨h3.le, ?_⟩
      rw [hs0, hz]
      have := bump_eq.1 b hb
      nlinarith
    exact Or.inr (by cases b; exacts [Or.inl hmem, Or.inr hmem])
  · intro hz
    refine ⟨stretch.symm z, ?_, stretch.apply_symm_apply z⟩
    obtain ⟨x, rfl⟩ := stretch.surjective z
    rw [stretch.symm_apply_apply]
    have hk := bump_nonneg (x 0)
    by_cases hy : x 1 ≤ 2
    · rcases hz with hz | hz | hz
      · rwa [stretch_of_le hy] at hz
      all_goals exact absurd hz.1 (by rw [stretch_of_le hy]; linarith)
    push Not at hy
    have hz1 := hs1 x
    rw [max_eq_left (show 0 ≤ x 1 - 2 by linarith)] at hz1
    have hx : x 0 ∈ Icc (-5 : ℝ) 5 ∧ x 1 ≤ 3 := by
      have htooth : ∀ b, stretch x ∈ tooth b → x 0 ∈ Icc (-5 : ℝ) 5 ∧ x 1 ≤ 3 := fun b hb => by
        obtain ⟨h₁, h₂⟩ := hb
        rw [hs0] at h₂
        have h' := bump_eq.1 b (by linarith : 40 * |x 0 - toothMiddle b| ≤ 2)
        have ha := abs_le.1 (show |x 0 - toothMiddle b| ≤ 1 / 20 by linarith)
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · cases b <;> simp [toothMiddle, sign] at ha <;> linarith
        · cases b <;> simp [toothMiddle, sign] at ha <;> linarith
        · nlinarith
      rcases hz with ⟨⟨h₀, -, h₃⟩, -⟩ | hz | hz
      · exact ⟨hs0 x ▸ h₀, by nlinarith⟩
      · exact htooth _ hz
      · exact htooth _ hz
    exact ⟨⟨hx.1, by linarith, hx.2⟩, by rintro (h | h) <;> linarith [hhole h]⟩

/-- The discs and strips make the rectangle without the holes and the teeth. -/
theorem support_graph : graph.support = (↑) ⁻¹' (holed ∪ (tooth false ∪ tooth true)) := by
  have hold : ∀ x : region, x.1 ∈ holed ↔
      (∃ b, x.1 ∈ cell b) ∨ (∃ b, ∃ q ∈ rect, loopPlane b q = x.1) ∨
      (|x.1 0| ≤ 1 / 2 ∧ x.1 1 ∈ Icc (0 : ℝ) 3) := fun x => by
    constructor
    · intro hx
      rcases (LollipopTwoGraph.support_graph.symm ▸ (show x ∈ Subtype.val ⁻¹' holed from hx) :
        x ∈ LollipopTwoGraph.graph.support) with h | h
      · obtain ⟨v, hv⟩ := mem_iUnion.1 h
        exact Or.inl ⟨_, hv⟩
      · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 h
        fin_cases e
        · exact Or.inr (Or.inl ⟨false, q, hq, rfl⟩)
        · exact Or.inr (Or.inl ⟨true, q, hq, rfl⟩)
        · refine Or.inr (Or.inr ⟨LollipopTwoGraph.abs_stick_le hq, ?_⟩)
          show LollipopTwoGraph.stickPlane q 1 ∈ Icc (0 : ℝ) 3
          rw [(LollipopTwoGraph.stickPlane_apply q).2]
          constructor <;> linarith [hq.2.1, hq.2.2]
    · intro h
      rcases h with ⟨b, hb⟩ | ⟨b, q, hq, hp⟩ | ⟨h₀, h₁⟩
      · refine (Set.ext_iff.1 LollipopTwoGraph.support_graph x).1 (Or.inl (mem_iUnion.2
          ⟨if b then 1 else 0, ?_⟩))
        cases b <;> simpa [LollipopTwoGraph.graph] using hb
      · refine (Set.ext_iff.1 LollipopTwoGraph.support_graph x).1 (Or.inr (mem_iUnion.2
          ⟨if b then 1 else 0, q, hq, ?_⟩))
        cases b <;> exact Subtype.ext hp
      · have h := abs_le.1 h₀
        refine ⟨⟨⟨by linarith, by linarith⟩, h₁⟩, ?_⟩
        rintro (hh | hh) <;> have := (mem_hole_iff _ _).1 hh <;> simp at this <;>
          linarith [le_abs_self (x.1 0 - 3), neg_le_abs (x.1 0 - 3), le_abs_self (x.1 0 + 3),
            neg_le_abs (x.1 0 + 3)]
  have htip : ∀ b, ∀ x ∈ tip b, x ∈ tooth b := fun b x hx => ⟨by linarith [hx.1], hx.2⟩
  ext x
  rw [mem_preimage, mem_union, hold]
  constructor
  · rintro (h | h)
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      have hv' : x.1 ∈ discPlane v := hv
      fin_cases v
      · exact Or.inl (Or.inl ⟨_, hv'⟩)
      · exact Or.inl (Or.inl ⟨_, hv'⟩)
      · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hv'
        exact Or.inl (Or.inr (Or.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩, h₃⟩))
      · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hv'
        exact Or.inl (Or.inr (Or.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩, h₃⟩))
      · exact Or.inr (Or.inl (htip _ _ hv'))
      · exact Or.inr (Or.inr (htip _ _ hv'))
    · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 h
      show ((∃ b, stripPlane e q ∈ cell b) ∨ _ ∨ _) ∨ _
      fin_cases e
      · exact Or.inl (Or.inr (Or.inl ⟨false, q, hq, rfl⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨true, q, hq, rfl⟩))
      · obtain ⟨a, b, c, d⟩ := slice_mem (a := (-1 / 2 : ℝ)) hq
        exact Or.inl (Or.inr (Or.inr ⟨abs_le.2 (show _ ≤ slice _ q 0 ∧ slice _ q 0 ≤ _ from
          ⟨by linarith, by linarith⟩), c, d⟩))
      · obtain ⟨a, b, c, d⟩ := slice_mem (a := (-1 / 10 : ℝ)) hq
        exact Or.inl (Or.inr (Or.inr ⟨abs_le.2 (show _ ≤ slice _ q 0 ∧ slice _ q 0 ≤ _ from
          ⟨by linarith, by linarith⟩), c, d⟩))
      · obtain ⟨a, b, c, d⟩ := slice_mem (a := (3 / 10 : ℝ)) hq
        exact Or.inl (Or.inr (Or.inr ⟨abs_le.2 (show _ ≤ slice _ q 0 ∧ slice _ q 0 ≤ _ from
          ⟨by linarith, by linarith⟩), c, d⟩))
      · exact Or.inr (Or.inl ⟨(stub_mem hq).1, (stub_mem hq).2.2⟩)
      · exact Or.inr (Or.inr ⟨(stub_mem hq).1, (stub_mem hq).2.2⟩)
  · have hdisc : ∀ v, x.1 ∈ discPlane v → x ∈ graph.support := fun v hv =>
      Or.inl (mem_iUnion.2 ⟨v, hv⟩)
    have hstrip : ∀ e, ∀ q ∈ rect, stripPlane e q = x.1 → x ∈ graph.support := fun e q hq hp =>
      Or.inr (mem_iUnion.2 ⟨e, q, hq, Subtype.ext hp⟩)
    have hslice : ∀ a, x.1 0 ∈ Icc a (a + 1 / 5) → x.1 1 ∈ Icc (0 : ℝ) 3 →
        ∃ q ∈ rect, slice a q = x.1 := fun a h₀ h₁ => by
      obtain ⟨t, ht, htu⟩ := exists_unitStep_eq (u := 5 * (x.1 0 - a))
        ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
      refine ⟨(t, 2 * x.1 1 / 3 - 1), ⟨ht, by linarith [h₁.1], by linarith [h₁.2]⟩, ?_⟩
      ext i
      fin_cases i <;> simp [slice, htu] <;> ring
    have hstub : ∀ b, x.1 ∈ tooth b → x.1 ∈ tip b ∨ ∃ q ∈ rect, stub b q = x.1 := fun b hb => by
      rcases le_total 4 (x.1 1) with h | h
      · exact Or.inl ⟨h, hb.2⟩
      obtain ⟨t, ht, htu⟩ := exists_unitStep_eq (u := x.1 1 - 3)
        ⟨by linarith [hb.1], by linarith⟩
      have hd : 0 < 5 - x.1 1 := by linarith
      refine Or.inr ⟨(t, 40 * (x.1 0 - toothMiddle b) / (5 - x.1 1)), ⟨ht, ?_⟩, ?_⟩
      · rw [mem_Icc, ← abs_le, abs_div, abs_mul, abs_of_pos hd, div_le_one hd]
        norm_num
        linarith [hb.2]
      · ext i
        fin_cases i
        · simp [stub, htu]
          field_simp
          ring
        · simp [stub, htu]
    rintro ((⟨b, hb⟩ | ⟨b, q, hq, hp⟩ | ⟨h₀, h₁⟩) | hb | hb)
    · cases b
      · exact hdisc 0 hb
      · exact hdisc 1 hb
    · cases b
      · exact hstrip 0 q hq hp
      · exact hstrip 1 q hq hp
    · obtain ⟨hl, hu⟩ := abs_le.1 h₀
      by_cases c₁ : x.1 0 ≤ -3 / 10
      · obtain ⟨q, hq, hp⟩ := hslice (-1 / 2) ⟨by linarith, by linarith⟩ h₁
        exact hstrip 2 q hq hp
      by_cases c₂ : x.1 0 ≤ -1 / 10
      · exact hdisc 2 ⟨⟨by linarith, c₂⟩, h₁⟩
      by_cases c₃ : x.1 0 ≤ 1 / 10
      · obtain ⟨q, hq, hp⟩ := hslice (-1 / 10) ⟨by linarith, by linarith⟩ h₁
        exact hstrip 3 q hq hp
      by_cases c₄ : x.1 0 ≤ 3 / 10
      · exact hdisc 3 ⟨⟨by linarith, c₄⟩, h₁⟩
      · obtain ⟨q, hq, hp⟩ := hslice (3 / 10) ⟨by linarith, by linarith⟩ h₁
        exact hstrip 4 q hq hp
    · rcases hstub _ hb with h | ⟨q, hq, hp⟩
      · exact hdisc 4 h
      · exact hstrip 5 q hq hp
    · rcases hstub _ hb with h | ⟨q, hq, hp⟩
      · exact hdisc 5 h
      · exact hstrip 6 q hq hp

/-- The plane without two points retracts by deformation onto the graph. -/
theorem isDeformationRetract_support : Topology.IsDeformationRetract graph.support := by
  let h : region ≃ₜ region := stretch.subtype fun x => (stretch_mem_iff x).symm
  have heq : h '' ((↑) ⁻¹' holed) = graph.support := by
    rw [support_graph, ← image_stretch_holed]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_image_of_mem stretch hy
    · rintro ⟨y, hy, hyx⟩
      exact ⟨⟨y, (stretch_mem_iff y).1 (hyx ▸ x.2)⟩, hy, Subtype.ext hyx⟩
  exact heq ▸ isDeformationRetract_holed.image h

end Skein.TwoPointGraph

end
