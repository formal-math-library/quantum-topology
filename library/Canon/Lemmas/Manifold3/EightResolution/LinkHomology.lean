/-
The link of the resolution is an integral homology sphere.
-/
import Canon.Lemmas.Manifold3.EightResolution.FreePieceHomology
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.Manifold3.EightResolution.Link
import Canon.Manifold3.HomologySphere

/-!
# The link is an integral homology sphere

Outside the spheres the resolution is the union of the central free piece and of a punctured
tube around the axis of each arm.  A tube deforms into its part in the free piece, so the first
homology of the union comes from the free piece, where it is detected by three winding numbers.
A small circle around the axis of each arm bounds in its tube; the winding numbers of the three
circles are `(-1, 2, 0)`, `(-2, 0, 3)` and `(6, -5, -5)`, whose determinant is `1`.  So the
first homology vanishes, and so does that of the link, a retract of the union.

## Main results

* `Manifold3.EightResolution.Stage.subsingleton_integralH1_punctured`
* `Manifold3.EightResolution.Resolution.exists_boundary_eq_link`: every `1`-cycle of the link
  bounds.
* `Manifold3.EightResolution.Resolution.isIntegralHomologySphere_link`
-/

open Set Topology Filter
open scoped Manifold ContDiff
open SingularHomology (integralH1)

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The punctured tube around the axis of an arm of length `m`. -/
abbrev PuncturedTube (m : ℕ) : Type := {p : ℂ × ℂ // p.2 ≠ 0 ∧ ‖transverse m p‖ < 1 / 4}

/-- The part of the punctured tube off the axis. -/
abbrev TubeOverlap (m : ℕ) : Type := {p : PuncturedTube m // p.1.1 ≠ 0}

/-- Changing the first coordinate by one of no bigger norm stays in the tube. -/
theorem norm_transverse_le {m : ℕ} {a a' b : ℂ} (h : ‖a'‖ ≤ ‖a‖) :
    ‖transverse m (a', b)‖ ≤ ‖transverse m (a, b)‖ := by
  simp only [transverse, norm_mul, norm_pow]
  gcongr

/-- The punctured tube is open. -/
theorem isOpen_puncturedTube (m : ℕ) :
    IsOpen {p : ℂ × ℂ | p.2 ≠ 0 ∧ ‖transverse m p‖ < 1 / 4} := by
  have h : Continuous fun p : ℂ × ℂ => ‖transverse m p‖ := by
    unfold transverse
    fun_prop
  exact (isOpen_ne_fun continuous_snd continuous_const).inter (isOpen_lt h continuous_const)

/-- A positive number so small that the point above a given `b` lies in the tube. -/
def smallRadius (m : ℕ) (b : ℂ) : ℝ := 1 / 5 / (1 + ‖b‖) ^ m

/-- The point off the axis above a given `b` lies in the tube. -/
theorem norm_transverse_smallRadius (m : ℕ) (b : ℂ) :
    ‖transverse m ((smallRadius m b : ℂ), b)‖ < 1 / 4 := by
  have hr : 0 ≤ smallRadius m b := by unfold smallRadius; positivity
  have h1 : smallRadius m b ≤ 1 := by
    unfold smallRadius
    rw [div_le_one (by positivity)]
    linarith [one_le_pow₀ (a := 1 + ‖b‖) (n := m) (by linarith [norm_nonneg b])]
  simp only [transverse, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  calc smallRadius m b ^ (m + 1) * ‖b‖ ^ m ≤ smallRadius m b * (1 + ‖b‖) ^ m := by
        gcongr
        · exact pow_le_of_le_one hr h1 (Nat.succ_ne_zero m)
        · linarith
    _ = 1 / 5 := by
        unfold smallRadius
        field_simp
    _ < 1 / 4 := by norm_num

/-- Pushing the tube off its axis. -/
def pushOff (m : ℕ) : C(PuncturedTube m, TubeOverlap m) where
  toFun p := ⟨⟨((smallRadius m p.1.2 : ℂ), p.1.2), p.2.1, norm_transverse_smallRadius m p.1.2⟩,
    Complex.ofReal_ne_zero.2 (by unfold smallRadius; positivity)⟩
  continuous_toFun := by
    have h : Continuous fun p : PuncturedTube m => smallRadius m p.1.2 := by
      unfold smallRadius
      exact continuous_const.div (by fun_prop) fun p => by positivity
    fun_prop

/-- The inclusion of the part off the axis. -/
def overlapIncl (m : ℕ) : C(TubeOverlap m, PuncturedTube m) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Pushing off is homotopic to the identity. -/
theorem overlapIncl_comp_pushOff (m : ℕ) :
    ((overlapIncl m).comp (pushOff m)).Homotopic (ContinuousMap.id _) := by
  refine ⟨{
    toFun := fun q => ⟨(((1 - (q.1 : ℝ) : ℝ) : ℂ) * (smallRadius m q.2.1.2 : ℂ) +
      ((q.1 : ℝ) : ℂ) * q.2.1.1, q.2.1.2), q.2.2.1, ?_⟩
    continuous_toFun := ?_
    map_zero_left := fun p => Subtype.ext (by simp [overlapIncl, pushOff])
    map_one_left := fun p => Subtype.ext (by simp) }⟩
  · set u : ℂ := (smallRadius m q.2.1.2 : ℂ)
    set a := q.2.1.1
    have hn : ‖((1 - (q.1 : ℝ) : ℝ) : ℂ) * u + ((q.1 : ℝ) : ℂ) * a‖ ≤ max ‖u‖ ‖a‖ := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2),
        Real.norm_of_nonneg q.1.2.1]
      calc _ ≤ (1 - (q.1 : ℝ)) * max ‖u‖ ‖a‖ + (q.1 : ℝ) * max ‖u‖ ‖a‖ := by
            have := q.1.2.1
            have := q.1.2.2
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = max ‖u‖ ‖a‖ := by ring
    rcases le_total ‖u‖ ‖a‖ with h | h
    · exact (norm_transverse_le (hn.trans (max_eq_right h).le)).trans_lt q.2.2.2
    · exact (norm_transverse_le (hn.trans (max_eq_left h).le)).trans_lt
        (norm_transverse_smallRadius m q.2.1.2)
  · have h : Continuous fun q : unitInterval × PuncturedTube m => smallRadius m q.2.1.2 := by
      unfold smallRadius
      exact continuous_const.div (by fun_prop) fun q => by positivity
    fun_prop

/-- The part of the tube off the axis is path-connected. -/
instance (m : ℕ) : PathConnectedSpace (TubeOverlap m) := by
  have hconv : Convex ℝ {w : ℂ × ℂ | ((m : ℝ) + 1) * w.1.re + (m : ℝ) * w.2.re <
      Real.log (1 / 4)} :=
    convex_halfSpace_lt ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ _
  have hne : {w : ℂ × ℂ | ((m : ℝ) + 1) * w.1.re + (m : ℝ) * w.2.re < Real.log (1 / 4)}.Nonempty :=
    ⟨((Real.log (1 / 4) - 1 : ℝ), 0), by
      have hlog : Real.log (1 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
      simp only [mem_ofPred_eq, Complex.ofReal_re, Complex.zero_re, mul_zero, add_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]⟩
  have := isPathConnected_iff_pathConnectedSpace.1 (hconv.isPathConnected hne)
  have key : ∀ w : ℂ × ℂ, ‖transverse m (Complex.exp w.1, Complex.exp w.2)‖ =
      Real.exp (((m : ℝ) + 1) * w.1.re + (m : ℝ) * w.2.re) := fun w => by
    simp only [transverse, norm_mul, norm_pow, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    rfl
  let e : C(↥{w : ℂ × ℂ | ((m : ℝ) + 1) * w.1.re + (m : ℝ) * w.2.re < Real.log (1 / 4)},
      TubeOverlap m) :=
    ⟨fun w => ⟨⟨(Complex.exp w.1.1, Complex.exp w.1.2), Complex.exp_ne_zero _, by
      rw [key]
      exact (Real.exp_lt_exp.2 w.2).trans_eq (Real.exp_log (by norm_num))⟩, Complex.exp_ne_zero _⟩, by fun_prop⟩
  refine Function.Surjective.pathConnectedSpace (f := e) ?_ e.continuous
  rintro ⟨⟨⟨a, b⟩, hb, hτ⟩, ha⟩
  refine ⟨⟨(Complex.log a, Complex.log b), ?_⟩, Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
  · have h := key (Complex.log a, Complex.log b)
    simp only [Complex.exp_log ha, Complex.exp_log hb] at h
    rw [h] at hτ
    exact (Real.lt_log_iff_exp_lt (by norm_num)).2 hτ
  · exact Complex.exp_log ha
  · exact Complex.exp_log hb

/-- The punctured tube is path-connected. -/
instance (m : ℕ) : PathConnectedSpace (PuncturedTube m) := by
  obtain ⟨H⟩ := overlapIncl_comp_pushOff m
  refine ⟨⟨⟨(0, 1), one_ne_zero, by simp [transverse]⟩⟩, fun p q => ?_⟩
  exact Joined.trans ⟨(H.evalAt p).symm⟩
    (((PathConnectedSpace.joined (pushOff m p) (pushOff m q)).map
      (overlapIncl m).continuous).trans ⟨H.evalAt q⟩)

namespace Stage

variable (S : Stage) (hS : S.m = bound)

/-- The resolution outside its spheres. -/
abbrev Punctured : Type := {x : S.carrier // 0 < S.rho x}

/-- The central free piece in it. -/
def freeMap : C(FreePiece, S.Punctured) where
  toFun p := ⟨S.freePoint p.1, S.rho_freePoint_pos p.2⟩
  continuous_toFun := ((S.isOpenEmbedding_sphere none).continuous.comp
    (Ruled.isOpenEmbedding_inr.continuous.comp continuous_subtype_val)).subtype_mk _

/-- The resolution outside its spheres is open. -/
theorem isOpen_punctured : IsOpen {x | 0 < S.rho x} :=
  isOpen_lt continuous_const S.continuous_rho

/-- The central free piece is open in it. -/
theorem isOpenEmbedding_freeMap : IsOpenEmbedding S.freeMap :=
  IsOpenEmbedding.of_comp S.freeMap S.isOpen_punctured.isOpenEmbedding_subtypeVal
    ((S.isOpenEmbedding_sphere none).comp
      (Ruled.isOpenEmbedding_inr.comp isOpen_centralFree.isOpenEmbedding_subtypeVal))

/-- The central free piece is path-connected. -/
theorem pathConnectedSpace_freePiece : PathConnectedSpace FreePiece :=
  isPathConnected_iff_pathConnectedSpace.1
    ((isOpen_centralFree.isConnected_iff_isPathConnected).1 isConnected_centralFree)

/-- The tube around the axis of an arm in it. -/
def tubeMap (i : Fin 3) : C(PuncturedTube (S.m i), S.Punctured) where
  toFun p := ⟨S.arm i p.1, rho_arm_pos hS i p.2.1 (p.2.2.trans (by norm_num))⟩
  continuous_toFun := (((S.isOpenEmbedding_arm i).continuous.comp Plane.continuous_mk).comp
    continuous_subtype_val).subtype_mk _

/-- The tubes are open in it. -/
theorem isOpenEmbedding_tubeMap (i : Fin 3) : IsOpenEmbedding (S.tubeMap hS i) :=
  IsOpenEmbedding.of_comp (S.tubeMap hS i) S.isOpen_punctured.isOpenEmbedding_subtypeVal
    (((S.isOpenEmbedding_arm i).comp
      (Homeomorph.mk Plane.coe.symm Plane.continuous_mk Plane.continuous_coe).isOpenEmbedding).comp
      (isOpen_puncturedTube (S.m i)).isOpenEmbedding_subtypeVal)

/-- Off the axis a point of a tube is a point of the free piece, in the coordinates of
`arm_eq`. -/
theorem basePoint_mem_centralFree (i : Fin 3) (p : TubeOverlap (S.m i)) :
    basePoint i (transverse (S.m i) p.1.1,
      p.1.1.1 ^ (-(S.m i : ℤ)) * p.1.1.2 ^ (1 - (S.m i : ℤ))) ∈ centralFree := by
  obtain ⟨⟨⟨a, b⟩, hb, hτ⟩, ha⟩ := p
  obtain ⟨q, hq, e⟩ := S.exists_arm_eq_freePoint i ha hb (hτ.trans (by norm_num))
  have h : basePoint i (transverse (S.m i) (a, b),
      a ^ (-(S.m i : ℤ)) * b ^ (1 - (S.m i : ℤ))) = q :=
    Ruled.isOpenEmbedding_inr.injective
      ((S.injective_sphere none) ((S.arm_eq i a b ha hb).symm.trans e))
  rw [h]
  exact hq

/-- The point of the free piece of a point of a tube off the axis. -/
def overlapPoint (i : Fin 3) (p : TubeOverlap (S.m i)) : FreePiece :=
  ⟨_, S.basePoint_mem_centralFree i p⟩

/-- It is the same point of the resolution. -/
theorem freeMap_overlapPoint (i : Fin 3) (p : TubeOverlap (S.m i)) :
    S.freeMap (S.overlapPoint i p) = S.tubeMap hS i p.1 :=
  Subtype.ext (S.arm_eq i p.1.1.1 p.1.1.2 p.2 p.1.2.1).symm

include hS in
/-- The change of coordinates is continuous. -/
theorem continuous_overlapPoint (i : Fin 3) : Continuous (S.overlapPoint i) := by
  have h : S.freeMap ∘ S.overlapPoint i = fun p => S.tubeMap hS i p.1 :=
    funext (S.freeMap_overlapPoint hS i)
  rw [S.isOpenEmbedding_freeMap.isInducing.continuous_iff, h]
  fun_prop

/-- The change of coordinates as a continuous map. -/
def overlapMap (i : Fin 3) : C(TubeOverlap (S.m i), FreePiece) :=
  ⟨S.overlapPoint i, S.continuous_overlapPoint hS i⟩

/-- The classes of a tube come from the free piece. -/
theorem range_map_tubeMap_le (i : Fin 3) :
    LinearMap.range (integralH1.map (S.tubeMap hS i)) ≤
      LinearMap.range (integralH1.map S.freeMap) := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, rfl⟩ :=
    integralH1.surjective_map_of_comp_homotopic_id (overlapIncl_comp_pushOff (S.m i)) y
  refine ⟨integralH1.map (S.overlapMap hS i) z, ?_⟩
  rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
    show S.freeMap.comp (S.overlapMap hS i) = (S.tubeMap hS i).comp (overlapIncl (S.m i)) from
      ContinuousMap.ext (S.freeMap_overlapPoint hS i)]

/-- The free piece meets a tube in the part off the axis. -/
theorem range_freeMap_inter_range_tubeMap (i : Fin 3) :
    range S.freeMap ∩ range (S.tubeMap hS i) =
      range fun p : TubeOverlap (S.m i) => S.tubeMap hS i p.1 := by
  ext x
  constructor
  · rintro ⟨⟨p, rfl⟩, ⟨⟨a, b⟩, hb, hτ⟩, hq⟩
    refine ⟨⟨⟨(a, b), hb, hτ⟩, fun ha => ?_⟩, hq⟩
    have h := congrArg Subtype.val hq
    change S.arm i (a, b) = S.freePoint p.1 at h
    rw [show a = 0 from ha] at h
    exact S.axis_notMem_free i b p.1 p.2 h
  · rintro ⟨p, rfl⟩
    exact ⟨⟨_, S.freeMap_overlapPoint hS i p⟩, mem_range_self _⟩

/-- Different tubes are disjoint. -/
theorem disjoint_range_tubeMap {i j : Fin 3} (h : i ≠ j) :
    Disjoint (range (S.tubeMap hS i)) (range (S.tubeMap hS j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact h (S.eq_of_arm_eq_arm i j p.1 q.1 p.2.2.le q.2.2.le (congrArg Subtype.val hq).symm)

/-- The free piece together with some of the tubes: open, path-connected, and with first
homology from the free piece. -/
theorem exists_free_union_tubes (s : Finset (Fin 3)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PathConnectedSpace Y) (ι : C(Y, S.Punctured)),
      IsOpenEmbedding ι ∧ range ι = range S.freeMap ∪ ⋃ j ∈ s, range (S.tubeMap hS j) ∧
        LinearMap.range (integralH1.map ι) ≤ LinearMap.range (integralH1.map S.freeMap) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨FreePiece, inferInstance, pathConnectedSpace_freePiece, S.freeMap,
      S.isOpenEmbedding_freeMap, by simp, le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨Y, _, _, ι, hι, hr, hle⟩ := ih
    have hW : range ι ∩ range (S.tubeMap hS i) =
        range fun p : TubeOverlap (S.m i) => S.tubeMap hS i p.1 := by
      rw [hr, union_inter_distrib_right, S.range_freeMap_inter_range_tubeMap hS i,
        iUnion₂_inter]
      refine union_eq_left.2 (iUnion₂_subset fun j hj => ?_)
      rw [(S.disjoint_range_tubeMap hS (ne_of_mem_of_not_mem hj hi)).inter_eq]
      exact empty_subset _
    obtain ⟨ι', hι', hr', hpc, hle'⟩ := integralH1.exists_union ι (S.tubeMap hS i) hι
      (S.isOpenEmbedding_tubeMap hS i) (hW ▸ isPathConnected_range (by fun_prop))
    refine ⟨_, inferInstance, hpc, ι', hι', ?_, hle'.trans (sup_le hle ?_)⟩
    · rw [hr', hr, Finset.set_biUnion_insert, union_assoc]
      congr 1
      exact union_comm _ _
    · exact S.range_map_tubeMap_le hS i

/-- The first homology outside the spheres comes from the free piece. -/
theorem surjective_map_freeMap (hS : S.m = bound) :
    Function.Surjective (integralH1.map S.freeMap) := by
  obtain ⟨Y, _, _, ι, hι, hr, hle⟩ := S.exists_free_union_tubes hS Finset.univ
  have hsurj : Function.Surjective ι := fun x => by
    change x ∈ range ι
    rw [hr]
    rcases (rho_pos_iff hS).1 x.2 with ⟨p, hp, h⟩ | ⟨i, b, hb, h⟩
    · exact Or.inl ⟨⟨p, hp⟩, Subtype.ext h.symm⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_univ i,
        ⟨(0, b), hb, by simp [transverse]⟩, Subtype.ext h.symm⟩)
  let e : Y ≃ₜ S.Punctured := hι.toIsEmbedding.toHomeomorphOfSurjective hsurj
  intro x
  refine LinearMap.mem_range.1 (hle ⟨integralH1.map ⟨e.symm, e.symm.continuous⟩ x, ?_⟩)
  rw [← integralH1.map_comp_apply,
    show ι.comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id _ from
      ContinuousMap.ext e.apply_symm_apply, integralH1.map_id, LinearMap.id_apply]

/-- The small circle around the axis of an arm. -/
def smallCircle (i : Fin 3) : C(Circle, TubeOverlap (S.m i)) where
  toFun z := ⟨⟨((z : ℂ) / 4, 1), one_ne_zero, by
    simp only [transverse, one_pow, mul_one, norm_pow, norm_div, Circle.norm_coe, RCLike.norm_ofNat]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 2 ≤ S.m i + 1 by rw [hS]; fin_cases i <;> simp [bound])) (by norm_num)⟩,
    by simp⟩
  continuous_toFun := by fun_prop

/-- The small circle bounds in its tube. -/
theorem map_freeMap_smallCircle (i : Fin 3) :
    integralH1.map S.freeMap (integralH1.map ((S.overlapMap hS i).comp (S.smallCircle hS i))
      circleGenerator) = 0 := by
  rw [← integralH1.map_comp_apply,
    show S.freeMap.comp ((S.overlapMap hS i).comp (S.smallCircle hS i)) =
      (S.tubeMap hS i).comp ((overlapIncl (S.m i)).comp (S.smallCircle hS i)) from
      ContinuousMap.ext fun z => S.freeMap_overlapPoint hS i _,
    integralH1.map_comp_apply, integralH1.map_eq_zero_of_homotopic_const
      (f := (overlapIncl (S.m i)).comp (S.smallCircle hS i))
      (y := ⟨(0, 1), one_ne_zero, by simp [transverse]⟩) ⟨{
        toFun := fun q => ⟨(((1 - (q.1 : ℝ) : ℝ) : ℂ) * ((q.2 : ℂ) / 4), 1), one_ne_zero, by
          refine lt_of_le_of_lt (norm_transverse_le (a := (q.2 : ℂ) / 4) ?_)
            (S.smallCircle hS i q.2).1.2.2
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]
          exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ q.1.2.1)⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => Subtype.ext (by simp [overlapIncl, smallCircle])
        map_one_left := fun z => Subtype.ext (by simp) }⟩, LinearMap.zero_apply, map_zero]

/-- The small circles in the coordinates of the free piece. -/
theorem coe_overlapMap_smallCircle (i : Fin 3) (z : Circle) :
    (S.overlapMap hS i (S.smallCircle hS i z)).1 =
      ![(4 * (z : ℂ) ^ (-1 : ℤ), (z : ℂ) ^ 2 / 16), (16 * (z : ℂ) ^ (-2 : ℤ), (z : ℂ) ^ 3 / 64 + 1),
        ((z : ℂ) ^ 6 / 4096, 1024 * (z : ℂ) ^ (-5 : ℤ))] i := by
  have hz := Circle.coe_ne_zero z
  have h0 : S.m 0 = 1 := by rw [hS]; rfl
  have h1 : S.m 1 = 2 := by rw [hS]; rfl
  have h2 : S.m 2 = 4 := by rw [hS]; rfl
  refine Prod.ext ?_ ?_ <;> fin_cases i <;>
    simp [overlapMap, overlapPoint, smallCircle, basePoint, blowup, transverse, h0, h1, h2,
      zpow_neg, zpow_ofNat] <;>
    field_simp <;> ring

/-- The three winding numbers of the small circles. -/
theorem winding_smallCircle (i : Fin 3) :
    winding (integralH1.map ((S.overlapMap hS i).comp (S.smallCircle hS i)) circleGenerator) =
      ![![-1, 2, 0], ![-2, 0, 3], ![6, -5, -5]] i := by
  funext k
  have hk := S.coe_overlapMap_smallCircle hS i
  have hk' : ∀ z, freeCoordinate k ((S.overlapMap hS i).comp (S.smallCircle hS i) z) =
      ![(S.overlapMap hS i (S.smallCircle hS i z)).1.1, (S.overlapMap hS i (S.smallCircle hS i z)).1.2,
        (S.overlapMap hS i (S.smallCircle hS i z)).1.2 - 1] k := fun z => by
    fin_cases k <;> rfl
  fin_cases i <;> fin_cases k
  · exact winding_map_generator _ 0 (c := 4) (by norm_num) (-1) fun z => by
      simp only [Fin.zero_eta] at hk' hk ⊢; rw [hk', hk]; simp [zpow_neg]
  · exact winding_map_generator _ 1 (c := 1 / 16) (by norm_num) 2 fun z => by
      simp only [Fin.zero_eta, Fin.mk_one] at hk' hk ⊢; rw [hk', hk]; simp [div_eq_inv_mul, zpow_ofNat]
  · exact winding_map_generator _ 2 (c := -1) (by norm_num) 0 fun z => by
      simp only [Fin.zero_eta, Fin.reduceFinMk] at hk' hk ⊢; rw [hk', hk]; simp [Circle.norm_coe]; norm_num
  · exact winding_map_generator _ 0 (c := 16) (by norm_num) (-2) fun z => by
      simp only [Fin.zero_eta, Fin.mk_one] at hk' hk ⊢; rw [hk', hk]; simp [zpow_neg]
  · exact winding_map_generator _ 1 (c := 1) one_ne_zero 0 fun z => by
      simp only [Fin.mk_one] at hk' hk ⊢; rw [hk', hk]; simp [Circle.norm_coe]; norm_num
  · exact winding_map_generator _ 2 (c := 1 / 64) (by norm_num) 3 fun z => by
      simp only [Fin.mk_one, Fin.reduceFinMk] at hk' hk ⊢; rw [hk', hk]; simp [div_eq_inv_mul, zpow_ofNat]
  · exact winding_map_generator _ 0 (c := 1 / 4096) (by norm_num) 6 fun z => by
      simp only [Fin.zero_eta, Fin.reduceFinMk] at hk' hk ⊢; rw [hk', hk]; simp [div_eq_inv_mul, zpow_ofNat]
  · exact winding_map_generator _ 1 (c := 1024) (by norm_num) (-5) fun z => by
      simp only [Fin.mk_one, Fin.reduceFinMk] at hk' hk ⊢; rw [hk', hk]; simp [zpow_neg]
  · exact winding_map_generator _ 2 (c := 1024) (by norm_num) (-5) fun z => by
      simp only [Fin.reduceFinMk] at hk' hk ⊢; rw [hk', hk]; simp [zpow_neg]

/-- **Outside the spheres the first homology vanishes.** -/
theorem subsingleton_integralH1_punctured (hS : S.m = bound) :
    Subsingleton (integralH1 S.Punctured) := by
  set R : Fin 3 → integralH1 FreePiece := fun i =>
    integralH1.map ((S.overlapMap hS i).comp (S.smallCircle hS i)) circleGenerator with hR
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := S.surjective_map_freeMap hS x
  set u := winding y 0
  set v := winding y 1
  set w := winding y 2
  have hy : y = (15 * u + 8 * v + 10 * w) • R 0 + (10 * u + 5 * v + 7 * w) • R 1 +
      (6 * u + 3 * v + 4 * w) • R 2 := by
    apply injective_winding
    funext k
    simp only [hR, map_add, map_zsmul, winding_smallCircle, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    fin_cases k <;> simp <;> ring
  rw [hy, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_freeMap_smallCircle,
    map_freeMap_smallCircle, map_freeMap_smallCircle]
  simp only [zsmul_zero, add_zero]

end Stage

namespace Resolution

variable (T : Resolution)

/-- The first homology of the link vanishes. -/
theorem subsingleton_integralH1_link : Subsingleton (integralH1 T.Link) := by
  have := T.stage.subsingleton_integralH1_punctured T.m_eq
  let j : C(T.Link, T.stage.Punctured) :=
    ⟨fun x => ⟨x.1, by rw [x.2]; exact one_pos⟩, by fun_prop⟩
  let r : C(T.stage.Punctured, T.Link) :=
    ⟨fun x => ⟨T.stage.project x.1, T.stage.rho_project x.2⟩,
      continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun x =>
        (T.stage.contMDiffAt_project x.2).continuousAt.comp continuous_subtype_val.continuousAt)⟩
  have hrj : r.comp j = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => Subtype.ext (T.stage.project_of_rho_eq_one x.2)
  exact (integralH1.surjective_map_of_comp_homotopic_id (f := r) (g := j)
    (hrj ▸ ContinuousMap.Homotopic.refl _)).subsingleton

/-- Every `1`-cycle of the link bounds. -/
theorem exists_boundary_eq_link {c : AlgebraicTopology.singularChain T.Link 1}
    (hc : AlgebraicTopology.singularChainBoundary T.Link 1 c = 0) :
    ∃ d : AlgebraicTopology.singularChain T.Link 2,
      AlgebraicTopology.singularChainBoundary T.Link 2 d = c :=
  AlgebraicTopology.exists_boundary_eq_of_subsingleton_homology 0
    T.subsingleton_integralH1_link hc

/-- **The link is an integral homology sphere.** -/
theorem isIntegralHomologySphere_link : IsIntegralHomologySphere (𝓡 3) T.Link :=
  ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    T.subsingleton_integralH1_link⟩

end Resolution

end EightResolution

end Manifold3
