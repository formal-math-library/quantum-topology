import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.LocalTrivialityRealInfinity
import Canon.Topology.FiberBundle.Principal

/-!
# The double cover of the space of lines by the unit vectors

A line of `ℝ^∞` has two unit vectors.  Together they form a principal bundle over the space of
lines, whose group is the group of the two signs.

## Main definitions

* `BO.UnitVector`: the unit vectors of `ℝ^∞`, with the action of the signs.
* `BO.unitVectors`: the double cover.
-/

open Function MulOpposite Set Topology
open scoped RealInfinity

noncomputable section

namespace BO

/-- The unit vectors of `ℝ^∞`. -/
def UnitVector : Type := {x : RealInfinity // RealInfinity.form x x = 1}

namespace UnitVector

instance : TopologicalSpace UnitVector := instTopologicalSpaceSubtype

instance : MulAction ℤˣᵐᵒᵖ UnitVector where
  smul g x := ⟨((g.unop : ℤ) : ℝ) • x.1, by
    obtain ⟨x, hx⟩ := x
    have hg : ((g.unop : ℤ) : ℝ) * ((g.unop : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    rw [map_smul, map_smul, LinearMap.smul_apply, hx, smul_smul, hg, one_smul]⟩
  one_smul x := Subtype.ext (by
    show (((1 : ℤˣ) : ℤ) : ℝ) • x.1 = x.1
    rw [Units.val_one, Int.cast_one, one_smul])
  mul_smul g h x := Subtype.ext (by
    show (((h.unop * g.unop : ℤˣ) : ℤ) : ℝ) • x.1 = ((g.unop : ℤ) : ℝ) • ((h.unop : ℤ) : ℝ) • x.1
    rw [smul_smul, Units.val_mul, Int.cast_mul, mul_comm])

instance : ContinuousSMul ℤˣᵐᵒᵖ UnitVector where
  continuous_smul := Continuous.subtype_mk (((continuous_of_discreteTopology
    (f := fun u : ℤˣ => ((u : ℤ) : ℝ))).comp (continuous_unop.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)) _

theorem smul_apply (g : ℤˣᵐᵒᵖ) (x : UnitVector) (i : ℕ) :
    (g • x).1 i = ((g.unop : ℤ) : ℝ) * x.1 i :=
  RealInfinity.smul_apply' _ x.1 i

theorem continuous_apply (i : ℕ) : Continuous fun x : UnitVector => x.1 i :=
  (RealInfinity.continuous_of_forall_stage (f := fun x => x i) fun k =>
    RealInfinity.continuous_stage_apply k i).comp continuous_subtype_val

theorem ne_zero (x : UnitVector) : x.1 ≠ 0 := fun h => zero_ne_one (α := ℝ) (by
  rw [← x.2, h, map_zero])

theorem exists_apply_ne_zero (x : UnitVector) : ∃ i, x.1 i ≠ 0 := by
  by_contra! h
  exact x.ne_zero (RealInfinity.ext' h)

/-- The line of a unit vector. -/
def line (x : UnitVector) : BO 1 :=
  ⟨ℝ ∙ x.1, by rw [← Module.finrank_eq_rank, finrank_span_singleton x.ne_zero]⟩

theorem line_smul (g : ℤˣᵐᵒᵖ) (x : UnitVector) : (g • x).line = x.line :=
  Subtype.ext (Submodule.span_singleton_smul_eq
    (IsUnit.mk0 _ (Int.cast_ne_zero.2 g.unop.ne_zero)) x.1)

/-- Two unit vectors of a line with a positive coordinate at the same place agree. -/
theorem injOn_line (i : ℕ) : InjOn line {x | 0 < x.1 i} := fun x hx y hy h => by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    ((congrArg Subtype.val h).le (Submodule.mem_span_singleton_self x.1))
  have h1 : RealInfinity.form (c • y.1) (c • y.1) = 1 := hc ▸ x.2
  have h2 : 0 < (c • y.1) i := hc ▸ hx
  rw [map_smul, map_smul, LinearMap.smul_apply, show RealInfinity.form y.1 y.1 = 1 from y.2,
    smul_eq_mul, smul_eq_mul, mul_one] at h1
  rw [RealInfinity.smul_apply'] at h2
  obtain rfl : c = 1 := by
    have : 0 < c := pos_of_mul_pos_left h2 (le_of_lt hy)
    nlinarith
  exact Subtype.ext (hc.symm.trans (one_smul ℝ _))

/-- A unit vector as a frame of its line. -/
def frame (x : UnitVector) : StiefelManifold ℝ RealInfinity 1 :=
  ⟨fun _ => x.1, linearIndependent_unique_iff.2 x.ne_zero⟩

theorem span_frame (x : UnitVector) : StiefelManifold.span x.frame = x.line :=
  Subtype.ext (congrArg (Submodule.span ℝ) range_const)

theorem continuous_line : Continuous line :=
  ((continuous_coinduced_rng (f := StiefelManifold.span (K := ℝ) (V := RealInfinity)
    (n := 1))).comp (f := frame)
      ((continuous_pi fun _ => continuous_subtype_val).subtype_mk _)).congr span_frame

/-- The unit vector in the direction of a vector that is not zero. -/
theorem exists_continuous_line_eq_span :
    ∃ N : StiefelManifold ℝ RealInfinity 1 → UnitVector, Continuous N ∧
      (∀ v, (N v).line = StiefelManifold.span v) ∧ ∀ x : UnitVector, N x.frame = x := by
  have hpos : ∀ v : StiefelManifold ℝ RealInfinity 1, 0 < RealInfinity.form (v.1 0) (v.1 0) :=
    fun v => RealInfinity.form_self_pos (v.2.ne_zero 0)
  have hv : Continuous fun v : StiefelManifold ℝ RealInfinity 1 => v.1 0 :=
    (_root_.continuous_apply 0).comp continuous_subtype_val
  have hs : ∀ v : StiefelManifold ℝ RealInfinity 1, √(RealInfinity.form (v.1 0) (v.1 0)) ≠ 0 :=
    fun v => (Real.sqrt_pos.2 (hpos v)).ne'
  let N : StiefelManifold ℝ RealInfinity 1 → UnitVector := fun v =>
    ⟨(√(RealInfinity.form (v.1 0) (v.1 0)))⁻¹ • v.1 0, by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← mul_inv,
        Real.mul_self_sqrt (hpos v).le, smul_eq_mul, inv_mul_cancel₀ (hpos v).ne']⟩
  refine ⟨N, Continuous.subtype_mk (((Real.continuous_sqrt.comp
    (RealInfinity.continuous_form_self.comp hv)).inv₀ hs).smul hv) _, fun v => Subtype.ext ?_,
      fun x => Subtype.ext ?_⟩
  · refine (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (hs v))) (v.1 0)).trans ?_
    show ℝ ∙ v.1 0 = Submodule.span ℝ (range v.1)
    rw [range_unique]
    rfl
  · show (√(RealInfinity.form x.1 x.1))⁻¹ • x.1 = x.1
    rw [show RealInfinity.form x.1 x.1 = 1 from x.2, Real.sqrt_one, inv_one, one_smul]

theorem surjective_line : Surjective line := fun L => by
  obtain ⟨N, -, hN, -⟩ := exists_continuous_line_eq_span
  obtain ⟨v, rfl⟩ := span_surjective L
  exact ⟨N v, hN v⟩

theorem isOpenMap_line : IsOpenMap line := fun W hW => by
  obtain ⟨N, hN, hline, hframe⟩ := exists_continuous_line_eq_span
  convert Grassmannian.isOpenMap_span _ (hW.preimage hN) using 1
  ext L
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.frame, show N x.frame ∈ W from mem_of_eq_of_mem (hframe x) hx, x.span_frame⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨N v, hv, hline v⟩

instance : Nonempty UnitVector :=
  ⟨⟨RealInfinity.unitVector 0, by
    rw [RealInfinity.form_apply]
    exact (Finsupp.sum_single_index (zero_mul _)).trans
      ((one_mul _).trans Finsupp.single_eq_same)⟩⟩

/-- The sign that makes the `i`-th coordinate positive. -/
def sign (i : ℕ) (x : UnitVector) : ℤˣ := if 0 < x.1 i then 1 else -1

theorem sign_smul_apply_pos {i : ℕ} {x : UnitVector} (hx : x.1 i ≠ 0) :
    0 < (op (x.sign i) • x).1 i := by
  rw [smul_apply, sign]
  split_ifs with h
  · simpa using h
  · simpa using lt_of_le_of_ne (not_lt.1 h) hx

theorem sign_smul {i : ℕ} {x : UnitVector} (hx : x.1 i ≠ 0) (g : ℤˣ) :
    (op g • x).sign i = x.sign i * g := by
  rw [sign, sign, smul_apply]
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · rcases lt_or_gt_of_ne hx with h | h
    · simp [h, h.le.not_gt]
    · simp [h, h.le]

theorem smul_smul_self (g : ℤˣ) (x : UnitVector) : op g • op g • x = x := by
  rw [smul_smul, ← op_mul, Int.units_mul_self, op_one, one_smul]

theorem isOpen_setOf_pos (i : ℕ) : IsOpen {x : UnitVector | 0 < x.1 i} :=
  isOpen_lt continuous_const (continuous_apply i)

theorem continuousOn_sign (i : ℕ) : ContinuousOn (sign i) {x | x.1 i ≠ 0} := fun x hx => by
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_gt_of_ne hx with h | h
  · exact continuousAt_const.congr (((isOpen_lt (continuous_apply i)
      continuous_const).eventually_mem h).mono fun y hy => (if_neg (le_of_lt hy).not_gt).symm)
  · exact continuousAt_const.congr (((isOpen_setOf_pos i).eventually_mem h).mono fun y hy =>
      (if_pos hy).symm)

/-- The double cover over the lines on which the `i`-th coordinate does not vanish. -/
def trivialization (i : ℕ) : Bundle.Trivialization ℤˣ line where
  toFun x := (x.line, x.sign i)
  invFun p := op p.2 • invFunOn line {x | 0 < x.1 i} p.1
  source := {x | x.1 i ≠ 0}
  target := (line '' {x | 0 < x.1 i}) ×ˢ univ
  baseSet := line '' {x | 0 < x.1 i}
  map_source' x hx := ⟨⟨_, sign_smul_apply_pos hx, line_smul _ _⟩, trivial⟩
  map_target' := by
    rintro ⟨_, g⟩ ⟨⟨x, hx, rfl⟩, -⟩
    rw [(injOn_line i).leftInvOn_invFunOn hx]
    show (op g • x).1 i ≠ 0
    rw [smul_apply]
    exact mul_ne_zero (Int.cast_ne_zero.2 g.ne_zero) (ne_of_gt hx)
  left_inv' x hx := by
    have h := (injOn_line i).leftInvOn_invFunOn (sign_smul_apply_pos hx)
    rw [line_smul] at h
    exact (congrArg (op (x.sign i) • ·) h).trans (smul_smul_self _ x)
  right_inv' := by
    rintro ⟨_, g⟩ ⟨⟨x, hx, rfl⟩, -⟩
    rw [(injOn_line i).leftInvOn_invFunOn hx]
    exact Prod.ext (line_smul _ x) ((sign_smul (ne_of_gt hx) g).trans
      ((congrArg (· * g) (if_pos hx)).trans (one_mul g)))
  open_source := isOpen_ne_fun (continuous_apply i) continuous_const
  open_target := (isOpenMap_line _ (isOpen_setOf_pos i)).prod isOpen_univ
  continuousOn_toFun := continuous_line.continuousOn.prodMk (continuousOn_sign i)
  continuousOn_invFun := continuous_smul.comp_continuousOn
    ((continuous_op.comp continuous_snd).continuousOn.prodMk
      (((isOpenMap_line.domRestrict (isOpen_setOf_pos i)).continuousOn_image_of_leftInvOn
        (injOn_line i).leftInvOn_invFunOn).comp continuousOn_fst fun _ hp => hp.1))
  open_baseSet := isOpenMap_line _ (isOpen_setOf_pos i)
  source_eq := by
    ext x
    refine ⟨fun hx => ⟨_, sign_smul_apply_pos hx, line_smul _ _⟩, ?_⟩
    rintro ⟨y, hy, h⟩ h0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      ((congrArg Subtype.val h).le (Submodule.mem_span_singleton_self y.1))
    have : y.1 i = 0 := by rw [← hc, RealInfinity.smul_apply', h0, mul_zero]
    exact (ne_of_gt hy) this
  target_eq := rfl
  proj_toFun _ _ := rfl

end UnitVector

/-- The double cover of the space of lines by the unit vectors. -/
def unitVectors : PrincipalBundle.{0} ℤˣ (BO 1) where
  E := UnitVector
  proj := UnitVector.line
  proj_smul := UnitVector.line_smul
  exists_trivialization L := by
    obtain ⟨x, rfl⟩ := UnitVector.surjective_line L
    obtain ⟨i, hi⟩ := x.exists_apply_ne_zero
    exact ⟨UnitVector.trivialization i, ⟨_, UnitVector.sign_smul_apply_pos hi,
      UnitVector.line_smul _ _⟩, fun _ => UnitVector.sign_smul⟩

end BO
