/-
Multi-diagrams of great circles and of concentric circles on the Riemann sphere.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Models.FloerAnalysis.FourCircles

/-!
# Multi-diagrams on the Riemann sphere

With the basepoints `0` and `∞` any round circle around the origin is a family of one circle with
one basepoint on each side.  Four great circles in general position give a quadruple, three
concentric circles a triple.

## Main definitions

* `FloerAnalysis.SphereMulti.quadruple`: the quadruple of the four great circles.
* `FloerAnalysis.SphereMulti.concentric`: the triple of the circles of radius `1`, `2`, `3`.
-/

open Set Topology Complex OnePoint Metric
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

noncomputable section

namespace FloerAnalysis.SphereMulti

open FourCircles (roundCurve)

/-- The basepoints `0` and `∞`. -/
def basepoint : Fin 2 → OnePoint ℂ := ![((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)]

/-- The two basepoints are different. -/
theorem basepoint_injective : Function.Injective basepoint := by
  intro m n h
  fin_cases m <;> fin_cases n <;> first
    | rfl
    | exact absurd h (OnePoint.coe_ne_infty _)
    | exact absurd h (OnePoint.infty_ne_coe _)

/-- The points of a round circle. -/
theorem mem_range_roundCurve {m : ℂ} {R : ℝ} (hR : 0 < R) {v : ℂ} :
    (v : OnePoint ℂ) ∈ range (roundCurve m R) ↔ dist v m = R := by
  constructor
  · rintro ⟨u, hu⟩
    rw [roundCurve, OnePoint.coe_eq_coe] at hu
    rw [← hu, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hR.le]
  · intro h
    refine ⟨⟨(v - m) / R, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_div, ← dist_eq_norm, h, Complex.norm_real, Real.norm_of_nonneg hR.le,
        div_self hR.ne']
    · have : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
      simp [roundCurve, mul_div_cancel₀ _ this]

/-- The point at infinity is on no round circle. -/
theorem infty_notMem_range_roundCurve {m : ℂ} {R : ℝ} :
    (∞ : OnePoint ℂ) ∉ range (roundCurve m R) := by
  rintro ⟨u, hu⟩
  exact OnePoint.coe_ne_infty _ hu

/-- The inner side of a round circle. -/
def inner (m : ℂ) (R : ℝ) : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' ball m R

/-- The outer side of a round circle. -/
def outer (m : ℂ) (R : ℝ) : Set (OnePoint ℂ) := (((↑) : ℂ → OnePoint ℂ) '' closedBall m R)ᶜ

/-- The inner side is preconnected. -/
theorem isPreconnected_inner (m : ℂ) (R : ℝ) : IsPreconnected (inner m R) :=
  (convex_ball m R).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

/-- The outer side is preconnected. -/
theorem isPreconnected_outer (m : ℂ) {R : ℝ} (hR : 0 ≤ R) : IsPreconnected (outer m R) := by
  refine isPreconnected_of_forall (∞ : OnePoint ℂ) fun x hx => ?_
  have hinf : (∞ : OnePoint ℂ) ∈ outer m R := by simp [outer]
  induction x using OnePoint.rec with
  | infty => exact ⟨{(∞ : OnePoint ℂ)}, singleton_subset_iff.2 hinf, rfl, rfl,
      isPreconnected_singleton⟩
  | coe v =>
    simp only [outer, mem_compl_iff, OnePoint.coe_injective.mem_set_image, mem_closedBall,
      not_le] at hx
    set ray := fun c : ℝ => ((m + c * (v - m) : ℂ) : OnePoint ℂ)
    have hvm : v - m ≠ 0 := sub_ne_zero.2 fun h => by simp [h] at hx; linarith
    have hRc : IsPreconnected (ray '' Ici (1 : ℝ)) :=
      isPreconnected_Ici.image _ (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn
    have hcl : (∞ : OnePoint ℂ) ∈ closure (ray '' Ici (1 : ℝ)) := by
      have ht : Filter.Tendsto ray Filter.atTop (𝓝 (∞ : OnePoint ℂ)) := by
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        refine Filter.tendsto_atTop_mono (f := fun c : ℝ => c * ‖v - m‖ - ‖m‖) (fun c => ?_)
          (Filter.tendsto_atTop_add_const_right _ _
            (Filter.tendsto_id.atTop_mul_const (norm_pos_iff.2 hvm)))
        have h1 := norm_sub_norm_le ((c : ℂ) * (v - m)) (-m)
        rw [norm_neg, sub_neg_eq_add, add_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
        nlinarith [le_abs_self c, norm_nonneg (v - m)]
      exact mem_closure_of_tendsto ht
        (Filter.eventually_atTop.2 ⟨1, fun c hc => ⟨c, hc, rfl⟩⟩)
    refine ⟨insert (∞ : OnePoint ℂ) (ray '' Ici (1 : ℝ)), insert_subset hinf ?_, mem_insert _ _,
      mem_insert_of_mem _ ⟨1, self_mem_Ici, by simp [ray]⟩,
      hRc.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)⟩
    rintro _ ⟨c, hc, rfl⟩
    simp only [ray, outer, mem_compl_iff, OnePoint.coe_injective.mem_set_image, mem_closedBall,
      not_le, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [dist_eq_norm] at hx
    rw [abs_of_pos (lt_of_lt_of_le one_pos hc)]
    exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _) hc)

/-- Off a round circle the sphere is the union of the two sides. -/
theorem inner_union_outer (m : ℂ) {R : ℝ} (hR : 0 < R) :
    inner m R ∪ outer m R = (range (roundCurve m R))ᶜ := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simp only [mem_union, mem_compl_iff, infty_notMem_range_roundCurve, not_false_iff, iff_true]
    exact Or.inr (by simp [outer])
  | coe v =>
    simp only [inner, outer, mem_union, mem_compl_iff, OnePoint.coe_injective.mem_set_image,
      mem_range_roundCurve hR, mem_ball, mem_closedBall, not_le]
    exact ⟨fun h => h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩

/-- A round circle around the origin has exactly one of the two basepoints on each side. -/
theorem existsUnique_component {m : ℂ} {R : ℝ} (h : ‖m‖ < R) {p : OnePoint ℂ}
    (hp : p ∉ range (roundCurve m R)) :
    ∃! i, basepoint i ∈ connectedComponentIn (range (roundCurve m R))ᶜ p := by
  have hR : 0 < R := (norm_nonneg m).trans_lt h
  have hU := inner_union_outer m hR
  have hi : IsOpen (inner m R) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have ho : IsOpen (outer m R) :=
    ((isCompact_closedBall m R).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hd : Disjoint (inner m R) (outer m R) :=
    disjoint_left.2 fun x hx hx' => hx' (image_mono ball_subset_closedBall hx)
  have h0 : basepoint 0 ∈ inner m R := ⟨0, by simpa [mem_ball] using h, rfl⟩
  have h1 : basepoint 1 ∈ outer m R := by simp [basepoint, outer]
  have hpre := isPreconnected_connectedComponentIn (F := (range (roundCurve m R))ᶜ) (x := p)
  have hmem : p ∈ connectedComponentIn (range (roundCurve m R))ᶜ p := mem_connectedComponentIn hp
  have hsub : connectedComponentIn (range (roundCurve m R))ᶜ p ⊆ inner m R ∪ outer m R :=
    hU ▸ connectedComponentIn_subset _ _
  rcases (hU ▸ hp : p ∈ inner m R ∪ outer m R) with hin | hout
  · refine ⟨0, (isPreconnected_inner m R).subset_connectedComponentIn hin
      (hU ▸ subset_union_left) h0, fun i hi' => ?_⟩
    have hs := hpre.subset_left_of_subset_union hi ho hd hsub ⟨p, hmem, hin⟩
    fin_cases i
    · rfl
    · exact absurd h1 (disjoint_left.1 hd (hs hi'))
  · refine ⟨1, (isPreconnected_outer m hR.le).subset_connectedComponentIn hout
      (hU ▸ subset_union_right) h1, fun i hi' => ?_⟩
    have hs := hpre.subset_left_of_subset_union ho hi hd.symm (by rwa [union_comm])
      ⟨p, hmem, hout⟩
    fin_cases i
    · exact absurd (hs hi') (disjoint_left.1 hd h0)
    · rfl

/-- The basepoints are off a round circle around the origin. -/
theorem basepoint_notMem {m : ℂ} {R : ℝ} (h : ‖m‖ < R) (i : Fin 2) :
    basepoint i ∉ range (roundCurve m R) := by
  fin_cases i
  · show ((0 : ℂ) : OnePoint ℂ) ∉ _
    rw [mem_range_roundCurve ((norm_nonneg m).trans_lt h)]
    simpa using h.ne
  · exact infty_notMem_range_roundCurve

/-- A family of one circle as a union. -/
theorem iUnion_range_const (c : Circle → OnePoint ℂ) : ⋃ _ : Fin 1, range c = range c :=
  iUnion_const _

/-- The centre of each great circle is at distance less than the radius from the origin. -/
theorem norm_dir_lt (i : Fin 4) : ‖-FourCircles.dir i‖ < Real.sqrt 2 := by
  rw [norm_neg, Complex.norm_def, FourCircles.normSq_dir]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

/-- The quadruple of the four great circles `|v + a| = √2`, `a = 1, i, -1, -i`. -/
def quadruple : MultiDiagram 4 where
  two_le := by norm_num
  genus := 0
  k := 2
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := OnePoint ℂ
  isOfType := Surface.isOfType_onePoint_complex
  curve i _ := FourCircles.curve i
  w := basepoint
  curve_isSmoothEmbedding i _ := FourCircles.isSmoothEmbedding_curve i
  curve_disjoint _ := fun a b h => absurd (Subsingleton.elim a b) h
  transverse _ _ h _ _ _ _ e := FourCircles.transverse h e
  no_triple_point i j l hij hjl hil _ _ _ := eq_empty_iff_forall_notMem.2 fun x hx =>
    FourCircles.no_triple hij hil hjl x (by simpa [FourCircles.range_curve, and_assoc] using hx)
  w_injective := basepoint_injective
  w_notMem m i := by
    rw [iUnion_range_const]
    exact basepoint_notMem (norm_dir_lt i) m
  component i p hp := by
    rw [iUnion_range_const] at hp ⊢
    exact existsUnique_component (norm_dir_lt i) hp

/-- The radii `1`, `2`, `3`. -/
def radius (i : Fin 3) : ℝ := (i : ℕ) + 1

/-- The radii are positive. -/
theorem radius_pos (i : Fin 3) : 0 < radius i := by
  unfold radius
  positivity

/-- The triple of the concentric circles of radius `1`, `2` and `3`. -/
def concentric : MultiDiagram 3 where
  two_le := by norm_num
  genus := 0
  k := 2
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := OnePoint ℂ
  isOfType := Surface.isOfType_onePoint_complex
  curve i _ := roundCurve 0 (radius i)
  w := basepoint
  curve_isSmoothEmbedding i _ := FourCircles.isSmoothEmbedding_roundCurve 0 (radius_pos i)
  curve_disjoint _ := fun a b h => absurd (Subsingleton.elim a b) h
  transverse i j h _ _ s t e := by
    have h1 : (roundCurve 0 (radius j) t) ∈ range (roundCurve 0 (radius i)) := ⟨s, e⟩
    rw [roundCurve, mem_range_roundCurve (radius_pos i)] at h1
    refine absurd ?_ h
    simp [radius, dist_eq_norm, Circle.norm_coe] at h1
    norm_cast at h1
    exact Fin.ext (by omega)
  no_triple_point i j l hij _ _ _ _ _ := eq_empty_iff_forall_notMem.2 fun x hx => by
    obtain ⟨⟨⟨s, hs⟩, t, ht⟩, -⟩ := hx
    have h1 : (roundCurve 0 (radius j) t) ∈ range (roundCurve 0 (radius i)) :=
      ⟨s, hs.trans ht.symm⟩
    rw [roundCurve, mem_range_roundCurve (radius_pos i)] at h1
    simp [radius, dist_eq_norm, Circle.norm_coe] at h1
    norm_cast at h1
    exact hij (Fin.ext (by omega))
  w_injective := basepoint_injective
  w_notMem m i := by
    rw [iUnion_range_const]
    exact basepoint_notMem (by simpa using radius_pos i) m
  component i p hp := by
    rw [iUnion_range_const] at hp ⊢
    exact existsUnique_component (by simpa using radius_pos i) hp

end FloerAnalysis.SphereMulti
