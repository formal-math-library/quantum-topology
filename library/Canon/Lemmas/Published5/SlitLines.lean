/-
Sectors with a slit as rectangles between a circle and three lines.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.Published5.ConcurrentLines
import Canon.Lemmas.Published5.SlitEnds
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Sectors with a slit between a circle and three lines

In the first symmetric product of the plane the curves are the unit circle and the lines through its
centre at the angles `-π / 3`, `0` and `π / 3`.  The sectors with a slit are the holomorphic
rectangles in one class.  Its index is one, and it avoids the basepoints outside the sector.

## Main results

* `Published5.SlitSector.isWFreeRectangle_sectorClass_iff`: the basepoints.
* `Published5.SlitSector.isRectangleIndex_sectorClass`: the index.
* `Published5.SlitSector.exists_isRectangleEnd_sectorClass`: the ends.
-/

open Complex Metric Set Filter
open HeegaardFloer hiding stripPoint
open HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open FloerAnalysis FloerAnalysis.StripPath TriangleModel
open scoped Topology Manifold ContDiff Real

noncomputable section

namespace Published5

/-! ### Positivity -/

section Positivity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Set S} {p : S} {x y v w : SymmetricProductSpace S d}

/-- A holomorphic rectangle for the complex structure misses the divisor of a point off the curves
exactly when its class has multiplicity zero there. -/
theorem isRectangleMultiplicity_zero_iff (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) (hpe : ∀ k, p ∉ e k)
    {φ : RectangleClass (torus a) (torus b) (torus c) (torus e) x y v w}
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hq : q ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ)
      (fun _ _ => complexStructure (SymmetricProductSpace S d)) φ) :
    IsRectangleMultiplicity p φ 0 ↔ ∀ z, p ∉ SymmetricProductSpace.points (q.2 z) := by
  obtain ⟨h, rfl, hs, hh⟩ := hq
  obtain ⟨h1, h2⟩ := rectangle_boundary_off hpa hpb hpc hpe h
  rw [isRectangleMultiplicity_mk_iff hpa hpb hpc hpe]
  constructor
  · rintro ⟨G, hG, hGl, hw⟩ z hz
    refine (Polygon.nonneg_of_hasWinding isOpen_univ (subset_univ _)
      (J := fun _ => complexStructure (SymmetricProductSpace S d)) (fun _ _ _ _ _ => rfl)
      hs (fun z hz _ => hh z hz) (fun z hz ⟨P, hk, hP⟩ => h1 z hz
        (hP ▸ SymmetricProductSpace.mem_points_mk.2 hk)) hG hGl hw).2 rfl z ?_
    obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (q.2 z)
    exact ⟨P, SymmetricProductSpace.mem_points_mk.1 (hP ▸ hz), hP⟩
  · intro hz
    refine hasDiscWinding_zero_of_forall_ne SymmetricProductSpace.isQuotientMap_mk
      SymmetricProductSpace.mk_eq_mk_iff (MultiplicityUnique.continuousOn_diskExtension q.2)
      fun z hz' P hP k hk => hz ⟨z, hz'⟩ ?_
    rw [← Pinch.diskExtension_coe q.2 ⟨z, hz'⟩, ← hP]
    exact SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩

end Positivity

namespace SlitSector

open ConcurrentLines

/-! ### The curves -/

/-- The unit circle and the lines through its centre at the angles `-π / 3`, `0` and `π / 3`, each
as a family of one curve. -/
def curves (i : Fin 4) : Fin 1 → Set ℂ :=
  single ((![sphere 0 1, line (-(π / 3)), line 0, line (π / 3)] : Fin 4 → Set ℂ) i)

/-- The rays near the positive reals are the parts of the lines in a sector. -/
theorem mem_ray_iff {θ : ℝ} (hθ : |θ| ≤ π / 3) {w : ℂ} :
    w ∈ ray θ ↔ w ∈ line θ ∧ ‖w‖ ≤ 2 * w.re := by
  refine ⟨fun h => ⟨mem_line_iff.2 ⟨‖w‖, h⟩, norm_le_of_mem_ray hθ h⟩, fun ⟨h, h'⟩ => ?_⟩
  obtain ⟨r, rfl⟩ := mem_line_iff.1 h
  have h1 := abs_le.1 hθ
  have h2 : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h0 : 0 ≤ r := by
    rw [re_ofReal_mul, exp_ofReal_mul_I_re] at h'
    by_contra hr
    nlinarith [norm_nonneg ((r : ℂ) * Complex.exp (θ * I)), not_le.1 hr]
  change _ = _
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg h0]

/-- The edges are the parts of the curves in a sector. -/
theorem mem_edges_iff {i : Fin 4} {w : ℂ} : w ∈ edges i ↔ w ∈ curves i 0 ∧ ‖w‖ ≤ 2 * w.re := by
  have h3 : |π / 3| ≤ π / 3 := (abs_of_nonneg (by positivity)).le
  fin_cases i
  · refine Iff.trans ?_ (and_congr_left' mem_sphere_zero_iff_norm.symm)
    exact and_congr_right fun h => by rw [h]
  · exact mem_ray_iff (by rwa [abs_neg])
  · exact mem_ray_iff (by rw [abs_zero]; positivity)
  · exact mem_ray_iff h3

/-- An open set that is not empty has points off the curves. -/
theorem exists_notMem_curves {s : Set ℂ} (hs : IsOpen s) (h : s.Nonempty) :
    ∃ p ∈ s, ∀ i, p ∉ curves i 0 := by
  have h0 : ∀ i, MeasureTheory.volume (curves i 0) = 0 := fun i => by
    fin_cases i
    · exact MeasureTheory.Measure.addHaar_sphere _ _ _
    all_goals exact MeasureTheory.Measure.addHaar_submodule _ _ (line_ne_top _)
  have h1 : ∀ᵐ p : ℂ, ∀ i, p ∉ curves i 0 :=
    MeasureTheory.ae_all_iff.2 fun i => MeasureTheory.measure_eq_zero_iff_ae_notMem.1 (h0 i)
  exact (MeasureTheory.Measure.dense_of_ae h1).inter_open_nonempty s hs h

/-- The boundary of the sector is on the curves. -/
theorem lt_of_notMem_curves {w : ℂ} (hw : ∀ i, w ∉ curves i 0) (h : ‖w‖ ≤ 2 * w.re) :
    ‖w‖ < 2 * w.re := by
  refine h.lt_of_ne fun h0 => ?_
  have h1 : w.im ^ 2 = (√3 * w.re) ^ 2 := by
    have h2 := Complex.sq_norm w
    rw [h0, normSq_apply] at h2
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have key : ∀ θ : ℝ, Real.cos θ = 1 / 2 → w.im = 2 * w.re * Real.sin θ → w ∈ line θ :=
    fun θ hc hs => mem_line_iff.2 ⟨2 * w.re, Complex.ext
      (by rw [re_ofReal_mul, exp_ofReal_mul_I_re, hc]; ring)
      (by rw [im_ofReal_mul, exp_ofReal_mul_I_im, hs])⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · exact hw 3 (key _ Real.cos_pi_div_three (by rw [h2, Real.sin_pi_div_three]; ring))
  · exact hw 1 (key _ (by rw [Real.cos_neg, Real.cos_pi_div_three])
      (by rw [h2, Real.sin_neg, Real.sin_pi_div_three]; ring))

/-! ### The image -/

/-- The values of the rectangles are in a sector of the unit disk. -/
theorem slit_mem (h : ℝ) (z : closedBall (0 : ℂ) 1) :
    ‖slit h z‖ ≤ 1 ∧ ‖slit h z‖ ≤ 2 * (slit h z).re := by
  have h1 : ∀ w, ‖corner w‖ ≤ 1 := fun w => by
    have h2 : ‖halfFun w‖ ≤ 1 := by
      rw [halfFun, norm_mul, norm_neg, norm_I, one_mul]
      exact (Orientation.bigonMap_mem_upperHalfDisc
        (by rw [norm_neg]; exact mem_closedBall_zero_iff.1 w.2)).1
    have h3 := norm_cpow_inv_nat (halfFun w) 3
    have h4 : ‖corner w‖ = ‖halfFun w‖ ^ (3⁻¹ : ℝ) := by exact_mod_cast h3
    exact h4.trans_le (Real.rpow_le_one (norm_nonneg _) h2 (by norm_num))
  obtain ⟨θ, hθ, k⟩ := isFactor_corner.mem_ray z
  obtain ⟨θ', hθ', k'⟩ := (isFactor_corner.translate (-h)).mem_ray z
  exact ⟨(norm_mul _ _).trans_le (mul_le_one₀ (h1 _) (norm_nonneg _) (h1 _)),
    norm_le_of_mem_ray ((abs_add_le θ θ').trans (by linarith)) (mul_mem_ray k k')⟩

/-- The vertices on the circle are different. -/
theorem exp_ne_exp : Complex.exp ((-(π / 3) : ℝ) * I) ≠ Complex.exp ((π / 3 : ℝ) * I) := fun h => by
  have h1 : 0 < Real.sin (π / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have h2 := congrArg Complex.im h
  rw [exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg] at h2
  linarith

/-- They are open maps of the open disk. -/
theorem isOpen_image {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : DiffContOnCl ℂ (diskExtension u) (ball 0 1)) (h : u bottomPoint ≠ u topPoint)
    {s : Set ℂ} (hs : IsOpen s) (hs' : s ⊆ ball 0 1) : IsOpen (diskExtension u '' s) := by
  refine (hu.differentiableOn.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball _ _).isPreconnected |>.resolve_left ?_ s hs' hs
  rintro ⟨c, hc⟩
  have h1 : EqOn (diskExtension u) (fun _ => c) (closedBall 0 1) :=
    EqOn.of_subset_closure hc hu.continuousOn_ball continuousOn_const ball_subset_closedBall
      (by rw [closure_ball _ one_ne_zero])
  have h2 : ∀ z : closedBall (0 : ℂ) 1, u z = c := fun z =>
    (StripDisc.diskExtension_apply z.2).symm.trans (h1 z.2)
  exact h ((h2 _).trans (h2 _).symm)

/-- The rectangles cover the points of the open sector off the curves. -/
theorem exists_slit_eq {h : ℝ} (hh : 0 < h) {p : ℂ} (hp : ‖p‖ < 1 ∧ ‖p‖ < 2 * p.re)
    (hi : p.im ≠ 0) : ∃ z, slit h z = p := by
  have hW := isWhitneyRectangle_slit hh
  obtain ⟨-, ⟨v1, -, -, v2⟩, -⟩ := isWhitneyRectangle_iff_stripArc.1 hW
  have hd : DiffContOnCl ℂ (diskExtension (slit h)) (ball 0 1) :=
    (isFactor_corner.mul (isFactor_corner.translate (-h))).1
  have hs3 : 0 < Real.sin (π / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have hf : ∀ z : closedBall (0 : ℂ) 1, diskExtension (slit h) z = slit h z := fun z =>
    StripDisc.diskExtension_apply z.2
  obtain ⟨ε, e, hε, he⟩ : ∃ (ε : ℝ) (e : closedBall (0 : ℂ) 1), 0 < ε * p.im ∧
      0 < ε * (slit h e).im := by
    rcases hi.lt_or_gt with h0 | h0
    · refine ⟨-1, bottomPoint, by linarith, ?_⟩
      rw [v1, exp_ofReal_mul_I_im, Real.sin_neg]
      linarith
    · refine ⟨1, topPoint, by linarith, ?_⟩
      rw [v2, exp_ofReal_mul_I_im]
      linarith
  set f := diskExtension (slit h)
  have hU : IsOpen (f '' ball 0 1) := isOpen_image hd
    (fun h0 => exp_ne_exp (v1.symm.trans (h0.trans v2))) isOpen_ball Subset.rfl
  set s : Set ℂ := {w | (‖w‖ < 1 ∧ ‖w‖ < 2 * w.re) ∧ 0 < ε * w.im}
  have hs : IsPreconnected s := by
    refine Convex.isPreconnected (convex_iff_forall_pos.2 fun a ha b hb r t hr ht hrt => ?_)
    have hn : ‖r • a + t • b‖ ≤ r * ‖a‖ + t * ‖b‖ := (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg ht.le])
    have k : ∀ {α β α' β' : ℝ}, α < α' → β < β' → r * α + t * β < r * α' + t * β' := fun h h' =>
      add_lt_add (mul_lt_mul_of_pos_left h hr) (mul_lt_mul_of_pos_left h' ht)
    refine ⟨⟨hn.trans_lt ((k ha.1.1 hb.1.1).trans_eq (by linarith)),
      hn.trans_lt ((k ha.1.2 hb.1.2).trans_eq ?_)⟩, ?_⟩
    · simp
      ring
    · have := k ha.2 hb.2
      simp
      linarith
  have h1 : (s ∩ f '' ball 0 1).Nonempty := by
    have h2 : ∀ᶠ z in 𝓝[ball 0 1] (e : ℂ), 0 < ε * (f z).im :=
      ((hd.continuousOn_ball e e.2).mono ball_subset_closedBall).eventually
        ((isOpen_lt continuous_const (by fun_prop : Continuous fun w : ℂ => ε * w.im)).mem_nhds
          (by rw [mem_ofPred_eq, hf]; exact he))
    have : (𝓝[ball (0 : ℂ) 1] (e : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_ball _ one_ne_zero]
      exact e.2)
    obtain ⟨z, hz, hz'⟩ := (h2.and self_mem_nhdsWithin).exists
    obtain ⟨q, ⟨⟨a, ha, rfl⟩, hq⟩, hq'⟩ := exists_notMem_curves (hU.inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun w : ℂ => ε * w.im)))
      ⟨f z, ⟨z, hz', rfl⟩, hz⟩
    have h3 := slit_mem h ⟨a, ball_subset_closedBall ha⟩
    rw [← hf] at h3
    exact ⟨f a, ⟨⟨h3.1.lt_of_ne fun h => hq' 0 (mem_sphere_zero_iff_norm.2 h),
      lt_of_notMem_curves hq' h3.2⟩, hq⟩, a, ha, rfl⟩
  have h2 : closure (f '' ball 0 1) ∩ s ⊆ f '' ball 0 1 := by
    rintro w ⟨hw, hws⟩
    have h3 : IsClosed (f '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hd.continuousOn_ball).isClosed
    obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) h3 hw
    refine ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h0 => ?_), rfl⟩
    obtain ⟨i, hi⟩ := exists_edge (h := h) (z := ⟨z, hz⟩) h0
    have h4 := hi (T := edges) hW
    rw [← hf] at h4
    fin_cases i
    · exact hws.1.1.ne h4.1
    · have := (re_im_of_mem_ray h4).1
      rw [Real.cos_neg, Real.cos_pi_div_three] at this
      linarith [hws.1.2]
    · have := (re_im_of_mem_ray h4).2
      rw [Real.sin_zero, mul_zero] at this
      exact hws.2.ne' (by rw [this, mul_zero])
    · have := (re_im_of_mem_ray h4).1
      rw [Real.cos_pi_div_three] at this
      linarith [hws.1.2]
  obtain ⟨z, hz, hzp⟩ := hs.subset_of_closure_inter_subset hU h1 h2 ⟨hp, hε⟩
  exact ⟨⟨z, ball_subset_closedBall hz⟩, (hf _).symm.trans hzp⟩

/-! ### The class of rectangles -/

/-- Rectangles in the plane and in its first symmetric product correspond. -/
theorem isWhitneyRectangle_symDisk_iff {h : ℝ} {A B C D : Set ℂ} {x y v w : ℂ}
    {u : C(closedBall (0 : ℂ) 1, ℂ)} :
    IsWhitneyRectangle h (torus (single A)) (torus (single B)) (torus (single C))
      (torus (single D)) (pt x) (pt y) (pt v) (pt w) (symDisk u) ↔
        IsWhitneyRectangle h A B C D x y v w u := by
  have hp : ∀ a b : ℂ, pt a = pt b ↔ a = b := fun a b =>
    ⟨fun h => congrFun (TorusModel.mk_injective h) 0, congrArg pt⟩
  simp only [IsWhitneyRectangle, symDisk_apply, hp]
  simp only [pt, mk_mem_torus_single_iff]

/-- A point of the plane as a divisor. -/
theorem mem_points_pt {p w : ℂ} : p ∈ SymmetricProductSpace.points (pt w) ↔ p = w :=
  SymmetricProductSpace.mem_points_mk.trans ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

/-- Rectangles whose values are in other subsets as well. -/
theorem isWhitneyRectangle_of_imp {T T' : Fin 4 → Set ℂ} {x y v w : ℂ} {h : ℝ}
    {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyRectangle h (T 0) (T 1) (T 2) (T 3) x y v w u)
    (hT : ∀ i z, u z ∈ T i → u z ∈ T' i) :
    IsWhitneyRectangle h (T' 0) (T' 1) (T' 2) (T' 3) x y v w u := by
  obtain ⟨hh, hv, ha, he⟩ := hu
  exact ⟨hh, hv, fun z hz hr => hT 0 z (ha z hz hr), fun z hz hr =>
    ⟨fun hi => hT 1 z ((he z hz hr).1 hi), fun hi hi' => hT 2 z ((he z hz hr).2.1 hi hi'),
      fun hi => hT 3 z ((he z hz hr).2.2 hi)⟩⟩

/-- Holomorphic disks in the plane and in its first symmetric product correspond. -/
theorem isHolomorphicDisk_symDisk_iff {u : C(closedBall (0 : ℂ) 1, ℂ)} :
    IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (fun _ => complexStructure (SymmetricProductSpace ℂ 1))
      (symDisk u) ↔ DiffContOnCl ℂ (diskExtension u) (ball 0 1) := by
  rw [diffContOnCl_iff, ← isHolomorphicDisk_planeDisk_iff]
  constructor
  · intro h
    have hh := ModuliTransport.isHolomorphicDisk_comp
      (ModuliTransport.intertwines_smul_I (CoefficientDiffeomorph.plane ω).symm) h
    have he : ((ModuliTransport.realDiffeomorph
        (CoefficientDiffeomorph.plane ω).symm).toHomeomorph :
          C(SymmetricProductSpace ℂ 1, Fin 1 → ℂ)).comp (symDisk u) = planeDisk u :=
      ContinuousMap.ext fun z => by
        have := (CoefficientDiffeomorph.plane ω).symm_apply_apply fun _ => u z
        rw [CoefficientDiffeomorph.plane_apply] at this
        exact (congrArg (CoefficientDiffeomorph.plane ω).symm (symDisk_apply u z)).trans this
    rwa [he] at hh
  · intro h
    have hh := ModuliTransport.isHolomorphicDisk_comp
      (ModuliTransport.intertwines_smul_I (CoefficientDiffeomorph.plane ω)) h
    have he : ((ModuliTransport.realDiffeomorph (CoefficientDiffeomorph.plane ω)).toHomeomorph :
          C(Fin 1 → ℂ, SymmetricProductSpace ℂ 1)).comp (planeDisk u) = symDisk u :=
      ContinuousMap.ext fun z => (CoefficientDiffeomorph.plane_apply ω _).trans
        (symDisk_apply u z).symm
    rwa [he] at hh

/-- The sectors with a slit are rectangles between the curves. -/
theorem isWhitneyRectangle_symDisk_slit {h : ℝ} (hh : 0 < h) :
    IsWhitneyRectangle h (torus (curves 0)) (torus (curves 1)) (torus (curves 2)) (torus (curves 3))
      (pt (Complex.exp ((-(π / 3) : ℝ) * I))) (pt 0) (pt 0) (pt (Complex.exp ((π / 3 : ℝ) * I)))
        (symDisk (slit h)) :=
  isWhitneyRectangle_symDisk_iff.2 (isWhitneyRectangle_of_imp (T := edges)
    (T' := fun i => curves i 0) (isWhitneyRectangle_slit hh) fun _ _ hz => (mem_edges_iff.1 hz).1)

/-- Their class. -/
def sectorClass : RectangleClass (torus (curves 0)) (torus (curves 1)) (torus (curves 2))
    (torus (curves 3)) (pt (Complex.exp ((-(π / 3) : ℝ) * I))) (pt 0) (pt 0)
      (pt (Complex.exp ((π / 3 : ℝ) * I))) :=
  Quotient.mk _ ⟨(1, symDisk (slit 1)), isWhitneyRectangle_symDisk_slit one_pos⟩

/-- They depend continuously on the height. -/
theorem continuous_symDisk_slit : Continuous fun h => symDisk (slit h) :=
  (ContinuousMap.continuous_postcomp _).comp ((ContinuousMap.continuous_postcomp
    (⟨fun w _ => w, by fun_prop⟩ : C(ℂ, Fin 1 → ℂ))).comp continuous_slit)

/-- They are holomorphic rectangles in this class. -/
theorem mem_rectangleModuli_sectorClass {h : ℝ} (hh : 0 < h) : (h, symDisk (slit h)) ∈
    rectangleModuli 𝓘(ℝ, Fin 1 → ℂ) (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1))
      sectorClass := by
  have : PathConnectedSpace (Ioi (0 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Ioi 0).isPathConnected ⟨1, mem_Ioi.2 one_pos⟩)
  obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨h, hh⟩ : Ioi (0 : ℝ)) ⟨1, mem_Ioi.2 one_pos⟩
  have hF : Continuous fun k : Ioi (0 : ℝ) => (⟨(k, symDisk (slit k)),
      isWhitneyRectangle_symDisk_slit k.2⟩ : WhitneyRectangle (torus (curves 0)) (torus (curves 1))
        (torus (curves 2)) (torus (curves 3)) _ _ _ _) :=
    (continuous_subtype_val.prodMk
      (continuous_symDisk_slit.comp continuous_subtype_val)).subtype_mk _
  exact ⟨isWhitneyRectangle_symDisk_slit hh, Quotient.sound ⟨γ.map hF⟩,
    isHolomorphicDisk_symDisk_iff.2 (isFactor_corner.mul (isFactor_corner.translate (-h))).1⟩

/-- **The holomorphic rectangles**: one of each height. -/
theorem rectangleModuli_sectorClass :
    rectangleModuli 𝓘(ℝ, Fin 1 → ℂ) (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1))
      sectorClass = {p | 0 < p.1 ∧ p.2 = symDisk (slit p.1)} := by
  refine Subset.antisymm (fun ⟨h, U⟩ hU => ?_) fun ⟨h, U⟩ ⟨hh, hU⟩ => ?_
  swap
  · obtain rfl : U = symDisk (slit h) := hU
    exact mem_rectangleModuli_sectorClass hh
  obtain ⟨u, rfl⟩ := exists_eq_symDisk U
  obtain ⟨hW, -, hs⟩ := id hU
  have hd := isHolomorphicDisk_symDisk_iff.1 hs
  have hW := isWhitneyRectangle_symDisk_iff.1 hW
  have hsec : ∀ z, ‖u z‖ ≤ 2 * (u z).re := by
    by_contra! hc
    obtain ⟨z, hz⟩ := hc
    have hO : IsOpen {w : ℂ | 2 * w.re < ‖w‖} := isOpen_lt (by fun_prop) continuous_norm
    have hN := hd.differentiableOn.continuousOn.isOpen_inter_preimage isOpen_ball hO
    have hne : (ball 0 1 ∩ diskExtension u ⁻¹' {w : ℂ | 2 * w.re < ‖w‖}).Nonempty := by
      have h1 : ∀ᶠ w in 𝓝[ball 0 1] (z : ℂ), 2 * (diskExtension u w).re < ‖diskExtension u w‖ :=
        ((hd.continuousOn_ball z z.2).mono ball_subset_closedBall).eventually (hO.mem_nhds (by
          rw [StripDisc.diskExtension_apply z.2]
          exact hz))
      have : (𝓝[ball (0 : ℂ) 1] (z : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [closure_ball _ one_ne_zero]
        exact z.2)
      obtain ⟨w, hw, hw'⟩ := (h1.and self_mem_nhdsWithin).exists
      exact ⟨w, hw', hw⟩
    obtain ⟨p, ⟨a, ha, rfl⟩, hp⟩ := exists_notMem_curves (isOpen_image hd (fun h0 => exp_ne_exp
      ((hW.2.1.1 bottomPoint rfl).symm.trans (h0.trans (hW.2.1.2.2.2 topPoint rfl)))) hN
        inter_subset_left) (hne.image _)
    have ha' := ball_subset_closedBall ha.1
    refine (isRectangleMultiplicity_zero_iff (fun _ => hp 0) (fun _ => hp 1) (fun _ => hp 2)
      (fun _ => hp 3) hU).1 ((isRectangleMultiplicity_zero_iff (fun _ => hp 0) (fun _ => hp 1)
        (fun _ => hp 2) (fun _ => hp 3) (mem_rectangleModuli_sectorClass one_pos)).2
          fun z hz => ?_) ⟨a, ha'⟩ ?_
    · rw [symDisk_apply, mem_points_pt] at hz
      exact (slit_mem 1 z).2.not_gt (hz ▸ ha.2)
    · rw [symDisk_apply, mem_points_pt]
      exact StripDisc.diskExtension_apply ha'
  exact ⟨hW.1, congrArg symDisk (eq_slit (isWhitneyRectangle_of_imp (T := fun i => curves i 0)
    (T' := edges) hW fun i z hz => mem_edges_iff.2 ⟨hz, hsec z⟩) hd)⟩

/-! ### The basepoints -/

/-- **The basepoints** off the curves are avoided by the class exactly when they are not in the open
sector. -/
theorem isWFreeRectangle_sectorClass_iff {k : ℕ} {p : Fin k → ℂ} (hp : ∀ i j, p i ∉ curves j 0) :
    IsWFreeRectangle p sectorClass ↔ ∀ i, min 1 (2 * (p i).re) ≤ ‖p i‖ := by
  have key : ∀ i, IsRectangleMultiplicity (p i) sectorClass 0 ↔
      min 1 (2 * (p i).re) ≤ ‖p i‖ := fun i => by
    refine (isRectangleMultiplicity_zero_iff (fun _ => hp i 0) (fun _ => hp i 1) (fun _ => hp i 2)
      (fun _ => hp i 3) (mem_rectangleModuli_sectorClass one_pos)).trans ?_
    simp only [symDisk_apply, mem_points_pt]
    rw [← not_lt, lt_min_iff]
    refine ⟨fun h hi => ?_, fun h z hz => h ?_⟩
    · obtain ⟨z, hz⟩ := exists_slit_eq one_pos hi fun h0 => hp i 2
        (mem_line_iff.2 ⟨(p i).re, Complex.ext (by simp) (by simp [h0])⟩)
      exact h z hz.symm
    · obtain ⟨h1, h2⟩ := slit_mem 1 z
      rw [← hz] at h1 h2
      exact ⟨h1.lt_of_ne fun h0 => hp i 0 (mem_sphere_zero_iff_norm.2 h0),
        lt_of_notMem_curves (hp i) h2⟩
  exact ⟨fun h i => (key i).1 ((h i 0).2 rfl), fun h i n => ⟨fun hn =>
    (existsUnique_isRectangleMultiplicity (fun _ => hp i 0) (fun _ => hp i 1) (fun _ => hp i 2)
      (fun _ => hp i 3) _).unique hn ((key i).2 (h i)), fun hn => hn ▸ (key i).2 (h i)⟩⟩

/-! ### The index -/

/-- The values of a rectangle on the arcs of the circle. -/
theorem mem_of_isWhitneyRectangle {A B C D : Set ℂ} {x y v w : ℂ} {h : ℝ}
    {u : C(closedBall (0 : ℂ) 1, ℂ)} (hu : IsWhitneyRectangle h A B C D x y v w u) :
    (∀ t ∈ Icc (-(π / 2)) (π / 2), u (circlePt t) ∈ A) ∧
      (∀ t ∈ Icc (π / 2) (fourthVertex h).arg, u (circlePt t) ∈ D) ∧
      (∀ t ∈ Icc (fourthVertex h).arg π, u (circlePt t) ∈ C) ∧
      ∀ t ∈ Icc π (3 * π / 2), u (circlePt t) ∈ B := by
  obtain ⟨hh, -, ha, he⟩ := hu
  obtain ⟨t1, t2⟩ := arg_fourthVertex_mem hh
  have e2 := (exp_arg_fourthVertex hh).2
  have hπ := Real.pi_pos
  have hre : ∀ t ∈ Icc (π / 2) (3 * π / 2), (circlePt t : ℂ).re ≤ 0 := fun t ht => by
    rw [re_circlePt]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  refine ⟨fun t ht => ha _ (norm_circlePt t) ?_, fun t ht =>
    (he _ (norm_circlePt t) (hre t ⟨ht.1, by linarith [ht.2]⟩)).2.2 ?_, fun t ht =>
    (he _ (norm_circlePt t) (hre t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.1 ?_ ?_,
    fun t ht => (he _ (norm_circlePt t) (hre t ⟨by linarith [ht.1], ht.2⟩)).1 ?_⟩
  · rw [re_circlePt]
    exact Real.cos_nonneg_of_mem_Icc ht
  · rw [im_circlePt, ← e2]
    exact sin_le_sin_of_le ht.1 ht.2 t2.le
  · rw [im_circlePt]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2
  · rw [im_circlePt, ← e2]
    exact sin_le_sin_of_le t1.le ht.1 ht.2
  · rw [im_circlePt, ← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])

/-- The unit circle is perpendicular to the lines through its centre. -/
theorem isCornerAngle_circle (α : ℝ) :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (single (sphere (0 : ℂ) 1)) (single (line α : Set ℂ))
      (fun _ => Complex.exp (α * I)) (π / 2) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := lineAngle_exp (α := α + π / 2) (β := α) (Θ := π / 2) (by linarith)
    (by linarith) (Or.inr (by ring))
  have h3 : I * Complex.exp (α * I) = Complex.exp ((α + π / 2 : ℝ) * I) := by
    rw [ofReal_add, add_mul, Complex.exp_add, mul_comm I]
    push_cast
    rw [exp_pi_div_two_mul_I]
  have h4 : Complex.exp (α * I) ∈ line α := mem_line_iff.2 ⟨1, by simp⟩
  refine (isCornerAngle_iff_of (mem_sphere_zero_iff_norm.2 (norm_exp_ofReal_mul_I α))
    (fun τ => ?_) (fun τ => isTangentVector_line_iff h4) h2).2 h1.symm
  rw [← h3]
  exact isTangentVector_sphere_iff (norm_exp_ofReal_mul_I α)

/-- The angle between two of the lines. -/
theorem isCornerAngle_lines {α β : ℝ} (h : β = α + π / 3) : IsCornerAngle (fun p : Fin 1 → ℂ => p)
    (single (line α : Set ℂ)) (single (line β : Set ℂ)) (fun _ => 0) (π / 3) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := lineAngle_exp (by linarith) (by linarith) (Or.inl h)
  exact (isCornerAngle_iff_of (line α).zero_mem
    (fun τ => isTangentVector_line_iff (line α).zero_mem)
    (fun τ => isTangentVector_line_iff (line β).zero_mem) h2).2 h1.symm

/-- **The index** of the class is one. -/
theorem isRectangleIndex_sectorClass :
    IsRectangleIndex (curves 0) (curves 1) (curves 2) (curves 3) sectorClass 1 := by
  refine ⟨_, rfl, ?_⟩
  have hW := isWhitneyRectangle_slit one_pos
  obtain ⟨h0, h3, h2, h1⟩ := mem_of_isWhitneyRectangle hW
  have hpt : ∀ w : ℂ, planeSym (fun _ : Fin 1 => w) = pt w := fun w =>
    CoefficientDiffeomorph.plane_apply 1 _
  have hl : ∀ {θ s t : ℝ}, (∀ r ∈ Icc s t, slit 1 (circlePt r) ∈ line θ) →
      IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (single (line θ : Set ℂ)) (planeDisk (slit 1))
        (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) s t fun _ => 2 * θ := fun {θ s t} h =>
    PlaneModel.isBoundaryAngle_of continuousOn_const fun r hr => ⟨h r hr,
      (isTangentVector_line_iff (h r hr)).2 ⟨1, (one_mul _).symm⟩, by
        rw [← Complex.exp_nat_mul]; push_cast; ring_nf⟩
  have hc : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (single (sphere (0 : ℂ) 1))
      (planeDisk (slit 1)) (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (-(π / 2)) (π / 2)
        fun t => π + 2 * (slit 1 (circlePt t)).arg := by
    have hs : ∀ t ∈ Icc (-(π / 2)) (π / 2), slit 1 (circlePt t) ∈ slitPlane := fun t ht =>
      mem_slitPlane_iff.2 (Or.inl (by linarith [(h0 t ht).2]))
    refine PlaneModel.isBoundaryAngle_of (v := fun t => I * slit 1 (circlePt t))
      (continuousOn_const.add (continuousOn_const.mul fun t ht =>
        ((continuousAt_arg (hs t ht)).comp (f := fun t => slit 1 (circlePt t))
          ((slit 1).continuous.comp continuous_circlePt).continuousAt).continuousWithinAt))
      fun t ht => ⟨mem_sphere_zero_iff_norm.2 (h0 t ht).1,
        (isTangentVector_sphere_iff (h0 t ht).1).2 ⟨1, (one_mul _).symm⟩, ?_⟩
    set p := slit 1 (circlePt t)
    have e := Complex.norm_mul_exp_arg_mul_I p
    rw [(h0 t ht).1, ofReal_one, one_mul] at e
    rw [show ((π + 2 * p.arg : ℝ) : ℂ) * I = (π : ℂ) * I + (2 : ℕ) * (p.arg * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul, e]
    linear_combination p ^ 2 * Complex.I_sq
  have key : HasRectangleIndex (fun p : Fin 1 → ℂ => p) (curves 0) (curves 1) (curves 2) (curves 3)
      1 (fun _ => Complex.exp ((-(π / 3) : ℝ) * I)) (fun _ => 0) (fun _ => 0)
      (fun _ => Complex.exp ((π / 3 : ℝ) * I)) (planeDisk (slit 1)) 1 := by
    refine ⟨_, _, _, _, _, _, _, _, _, (isTrivialization_iff _ _).2 fun _ _ =>
        ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
      hc, hl fun t ht => (mem_edges_iff (i := 3).1 (h3 t ht)).1,
      hl fun t ht => (mem_edges_iff (i := 2).1 (h2 t ht)).1,
      hl fun t ht => (mem_edges_iff (i := 1).1 (h1 t ht)).1, isCornerAngle_circle _,
      isCornerAngle_lines (by ring), isCornerAngle_lines (by ring), isCornerAngle_circle _, ?_⟩
    have ha : ∀ {θ : ℝ}, |θ| < π → (Complex.exp (θ * I)).arg = θ := fun {θ} h => by
      rw [Complex.exp_mul_I]
      exact_mod_cast arg_cos_add_sin_mul_I ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩
    have hπ := Real.pi_pos
    rw [hW.2.1.2.2.2 _ coe_circlePt_pi_div_two, hW.2.1.1 _ coe_circlePt_neg_pi_div_two,
      ha (by rw [abs_of_pos (by positivity)]; linarith),
      ha (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)]
    push_cast
    ring
  have := hasRectangleIndex_comp planeSym key
  rwa [planeSym_comp, hpt, hpt, hpt] at this

/-! ### The ends -/

/-- Triangles in the plane and in its first symmetric product. -/
theorem symDisk_mem_holomorphicTriangles {i j l : Fin 4} {x y v : ℂ}
    (f : ↥(holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) (edges i) (edges j) (edges l) x y v)) :
    symDisk f.1 ∈ holomorphicTriangles 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace ℂ 1)) (torus (curves i)) (torus (curves j))
        (torus (curves l)) (pt x) (pt y) (pt v) := by
  obtain ⟨f, ψ, ⟨hx, hy, hv, hi, hj, hl⟩, -, hs⟩ := f
  have hm : ∀ {i z}, f z ∈ edges i → symDisk f z ∈ torus (curves i) := fun h => by
    rw [symDisk_apply]
    exact (mk_mem_torus_single_iff _).2 (mem_edges_iff.1 h).1
  have hp : ∀ {z x}, f z = x → symDisk f z = pt x := fun h => by rw [symDisk_apply, h]
  have hW : IsWhitneyTriangle (torus (curves i)) (torus (curves j)) (torus (curves l)) (pt x) (pt y)
      (pt v) (symDisk f) := ⟨fun z hz => hp (hx z hz), fun z hz => hp (hy z hz),
    fun z hz => hp (hv z hz), fun z hz hr => hm (hi z hz hr), fun z hz hr h => hm (hj z hz hr h),
    fun z hz hr h => hm (hl z hz hr h)⟩
  exact ⟨Quot.mk _ ⟨_, hW⟩, hW, rfl,
    isHolomorphicDisk_symDisk_iff.2 (isHolomorphic_rotation_iff.1 hs)⟩

/-- Continuous maps keep the convergence of maps that break. -/
theorem breaksInto_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (F : C(X, Y))
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {r : ℕ → ℝ} {f g : C(closedBall (0 : ℂ) 1, X)}
    (h : BreaksInto u r f g) : BreaksInto (fun n => F.comp (u n)) r (F.comp f) (F.comp g) := by
  have hd : ∀ (u : C(closedBall (0 : ℂ) 1, X)) z,
      diskExtension (F.comp u) z = F (diskExtension u z) := fun u z => by
    unfold diskExtension
    split_ifs <;> rfl
  refine ⟨h.1, (F.continuous_postcomp.tendsto _).comp h.2.1,
    (F.continuous_postcomp.tendsto _).comp h.2.2.1, fun U hU => ?_⟩
  rw [hd] at hU
  simp only [hd]
  exact h.2.2.2 _ (F.continuous.continuousAt hU)

/-- **The ends** of the space of these rectangles. -/
theorem exists_isRectangleEnd_sectorClass :
    ∃ (b b' : BrokenRectangle 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (fun _ _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1)) (fun i => torus (curves i))
        (pt (Complex.exp ((-(π / 3) : ℝ) * I))) (pt 0) (pt 0)
        (pt (Complex.exp ((π / 3 : ℝ) * I))))
      (γ : ℝ ≃ₜ ↥(rectangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1)) sectorClass)),
      IsRectangleEnd b γ ∧ IsRectangleEnd b' (γ ∘ Neg.neg) := by
  obtain ⟨z, z', f, g, f', g', hT, hF, -⟩ := exists_breaks
  let F : C(ℂ, SymmetricProductSpace ℂ 1) :=
    ⟨pt, SymmetricProductSpace.isQuotientMap_mk.continuous.comp (by fun_prop)⟩
  have he : ∀ u, symDisk u = F.comp u := fun u => ContinuousMap.ext (symDisk_apply u)
  have key := isRectangleEnd_familyLine
    (P := fun _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
    (K := fun _ _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
    (T := fun i => torus (curves i)) continuous_symDisk_slit rectangleModuli_sectorClass
    (f := ⟨_, symDisk_mem_holomorphicTriangles f⟩) (g := ⟨_, symDisk_mem_holomorphicTriangles g⟩)
    (f' := ⟨_, symDisk_mem_holomorphicTriangles f'⟩)
    (g' := ⟨_, symDisk_mem_holomorphicTriangles g'⟩) (fun h hh => ?_) fun h hp hh => ?_
  · exact ⟨_, _, _, key⟩
  · have := breaksInto_comp F (hT h hh)
    simp only [← he] at this
    exact this
  · have := breaksInto_comp F (hF h hp hh)
    simp only [BreaksFlat, he]
    exact this

end SlitSector

end Published5

end
