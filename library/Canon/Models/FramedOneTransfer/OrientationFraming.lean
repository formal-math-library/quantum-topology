import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Topology.VectorBundle.Framing

open Set Topology Manifold Bundle Module
open scoped Manifold ContDiff

noncomputable section

namespace FramedOneTransfer

/-- The model fibre `ℝ¹` of the tangent bundle of a `𝓡∂ 1`-manifold. -/
abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- The standard unit vector of `ℝ¹`. -/
def e1 : E1 := EuclideanSpace.single 0 1

/-- The standard orientation of `ℝ¹`. -/
def stdOrientation : Orientation ℝ E1 (Fin 1) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation

/-- The only coordinate of a vector of `ℝ¹`. -/
def c0 (v : E1) : ℝ := v.ofLp 0

/-- A vector of `ℝ¹` is its coordinate times `e1`. -/
theorem eq_c0_smul (v : E1) : v = c0 v • e1 := by
  ext i
  fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, c0, e1, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
    mul_one]

/-- A vector of `ℝ¹` vanishes iff its coordinate does. -/
theorem c0_eq_zero_iff (v : E1) : c0 v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  rw [eq_c0_smul v, h, zero_smul]

/-- `c0 e1 = 1`. -/
theorem c0_e1 : c0 e1 = 1 := by
  simp only [c0, e1, Fin.isValue, PiLp.single_eq_same]

/-- `c0` is linear. -/
theorem c0_smul_add (a : ℝ) (v w : E1) : c0 (a • v + w) = a * c0 v + c0 w := by
  simp only [c0, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- A basis of `ℝ¹` has the standard orientation iff its vector has positive coordinate. -/
theorem orientation_eq_std_iff (b : Basis (Fin 1) ℝ E1) :
    b.orientation = stdOrientation ↔ 0 < c0 (b 0) := by
  rw [stdOrientation, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    Matrix.det_fin_one, Basis.toMatrix_apply]
  simp only [Fin.isValue, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, c0]

/-- A linear map of `ℝ¹` multiplies the coordinate by its value on `e1`. -/
theorem c0_linear (L : E1 →ₗ[ℝ] E1) (v : E1) : c0 (L v) = c0 v * c0 (L e1) := by
  conv_lhs => rw [eq_c0_smul v, L.map_smul]
  simp only [c0, Fin.isValue, PiLp.smul_apply, smul_eq_mul]

/-- `finrank ℝ ℝ¹ = 1`. -/
theorem finrank_E1 : finrank ℝ E1 = 1 := finrank_euclideanSpace_fin

/-- The basis `(v)` of `ℝ¹` given by a nonzero vector. -/
def basisOf (v : E1) (hv : v ≠ 0) : Basis (Fin 1) ℝ E1 :=
  FiniteDimensional.basisSingleton (Fin 1) finrank_E1 v hv

/-- `basisOf v` consists of `v`. -/
theorem basisOf_apply (v : E1) (hv : v ≠ 0) (i : Fin 1) : basisOf v hv i = v :=
  FiniteDimensional.basisSingleton_apply (Fin 1) finrank_E1 v hv i

open scoped Classical in
/-- The sign `±1` of an orientation of `ℝ¹` against the standard one. -/
def sgn (o : Orientation ℝ E1 (Fin 1)) : ℝ := if o = stdOrientation then 1 else -1

/-- The sign is `±1`, hence nonzero. -/
theorem sgn_ne_zero (o : Orientation ℝ E1 (Fin 1)) : sgn o ≠ 0 := by
  unfold sgn
  split_ifs <;> norm_num

/-- The sign squares to one. -/
theorem sgn_mul_self (o : Orientation ℝ E1 (Fin 1)) : sgn o * sgn o = 1 := by
  unfold sgn
  split_ifs <;> norm_num

/-- A basis of `ℝ¹` is positive for `o` iff its vector lies on the side of `o`. -/
theorem orientation_eq_iff (o : Orientation ℝ E1 (Fin 1)) (b : Basis (Fin 1) ℝ E1) :
    b.orientation = o ↔ 0 < sgn o * c0 (b 0) := by
  unfold sgn
  split_ifs with h
  · rw [h, one_mul]
    exact orientation_eq_std_iff b
  · have hc : Fintype.card (Fin 1) = finrank ℝ E1 := by rw [finrank_E1, Fintype.card_fin]
    have ho : o = -stdOrientation := (Orientation.ne_iff_eq_neg o _ hc).mp h
    have hb : c0 (b 0) ≠ 0 := fun h0 => b.ne_zero 0 ((c0_eq_zero_iff _).mp h0)
    rw [ho, ← Orientation.ne_iff_eq_neg _ _ hc, Ne, orientation_eq_std_iff]
    constructor
    · intro h'
      exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (not_lt.mp h') hb)
    · intro h' h''
      linarith

/-- The positive half-line `{v | 0 < sgn o * v₀}` of an orientation `o` of `ℝ¹`. -/
def posSet (o : Orientation ℝ E1 (Fin 1)) : Set E1 := {v | 0 < sgn o * c0 v}

/-- The positive half-line is convex. -/
theorem convex_posSet (o : Orientation ℝ E1 (Fin 1)) : Convex ℝ (posSet o) := by
  have hl : IsLinearMap ℝ fun v : E1 => sgn o * c0 v :=
    ⟨fun v w => by
      have := c0_smul_add 1 v w
      rw [one_smul, one_mul] at this
      rw [this, mul_add],
    fun a v => by
      have := c0_smul_add a v 0
      rw [add_zero] at this
      rw [this, smul_eq_mul, (c0_eq_zero_iff 0).mpr rfl, add_zero]
      ring⟩
  exact (convex_Ioi (0 : ℝ)).is_linear_preimage hl

/-- A positive vector is nonzero. -/
theorem ne_zero_of_mem_posSet {o : Orientation ℝ E1 (Fin 1)} {v : E1} (hv : v ∈ posSet o) :
    v ≠ 0 := by
  rintro rfl
  have : c0 (0 : E1) = 0 := (c0_eq_zero_iff 0).mpr rfl
  have hv0 : 0 < sgn o * c0 (0 : E1) := hv
  rw [this, mul_zero] at hv0
  exact lt_irrefl 0 hv0

/-- A positive vector spans a basis of orientation `o`. -/
theorem basisOf_orientation {o : Orientation ℝ E1 (Fin 1)} {v : E1} (hv : v ∈ posSet o) :
    (basisOf v (ne_zero_of_mem_posSet hv)).orientation = o := by
  rw [orientation_eq_iff, basisOf_apply]
  exact hv

/-- The orientation of a nonzero vector `v` is positive iff `v` is in the positive half-line. -/
theorem basisOf_orientation_iff (o : Orientation ℝ E1 (Fin 1)) (v : E1) (hv : v ≠ 0) :
    (basisOf v hv).orientation = o ↔ v ∈ posSet o := by
  rw [orientation_eq_iff, basisOf_apply]
  rfl

/-- `c0 (a • v) = a * c0 v`. -/
theorem c0_smul (a : ℝ) (v : E1) : c0 (a • v) = a * c0 v := by
  rw [← add_zero (a • v), c0_smul_add, (c0_eq_zero_iff 0).mpr rfl, add_zero]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]

/-- The positive half-line of `T_x W` for a tangent orientation `o`. -/
def tangentPos [IsManifold (𝓡∂ 1) 1 W] (o : TangentOrientation (𝓡∂ 1) W 1) (x : W) :
    Set (TangentSpace (𝓡∂ 1) x) :=
  posSet (o.toFun x)

/-- A frame vector of `ℝ¹` lies on the positive half-line of `q` after the sign `s` of the
frame. -/
theorem frame_mem_posSet (q : Orientation ℝ E1 (Fin 1)) (b : Basis (Fin 1) ℝ E1) (s : Bool)
    (h : b.orientation = q ↔ s) : (if s then (1 : ℝ) else -1) • b 0 ∈ posSet q := by
  have key := orientation_eq_iff q b
  have hb : c0 (b 0) ≠ 0 := fun h0 => b.ne_zero 0 ((c0_eq_zero_iff _).mp h0)
  show 0 < sgn q * c0 _
  rw [c0_smul]
  cases s
  · have hn : ¬ 0 < sgn q * c0 (b 0) := fun hp => by
      have := h.mp (key.mpr hp)
      exact Bool.false_ne_true this
    have hne : sgn q * c0 (b 0) ≠ 0 := mul_ne_zero (sgn_ne_zero _) hb
    have hlt := lt_of_le_of_ne (not_lt.mp hn) hne
    rw [if_neg Bool.false_ne_true]
    linarith
  · rw [if_pos rfl, one_mul]
    exact key.mp (h.mpr rfl)

/-- (a) On a σ-compact Hausdorff `𝓡∂ 1`-manifold, a tangent orientation has a continuous
vector field positive for it (a partition of unity glues the signed local frames; the positive
half-lines are convex). -/
theorem exists_positive_field [IsManifold (𝓡∂ 1) ∞ W] [T2Space W] [SigmaCompactSpace W]
    (o : TangentOrientation (𝓡∂ 1) W 1) :
    ∃ X : ContMDiffSection (𝓡∂ 1) E1 0 (TangentSpace (𝓡∂ 1) : W → Type),
      ∀ x, X x ∈ tangentPos o x := by
  refine exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ 1) (TangentSpace (𝓡∂ 1))
    (tangentPos o) (fun x => convex_posSet _) fun x₀ => ?_
  obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame x₀
  refine ⟨U, hU, fun x => (if s then (1 : ℝ) else -1) • (v 0 x).2, ?_, fun y hy => ?_⟩
  · have h1 : ContMDiffOn (𝓡∂ 1) ((𝓡∂ 1).prod 𝓘(ℝ, E1)) 0
        (fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (v 0 x).2) U := by
      rw [contMDiffOn_zero_iff]
      refine (hv 0).congr fun x hx => ?_
      obtain ⟨b, hb, -⟩ := h x hx
      have hp := (hb 0).1
      revert hp
      generalize v 0 x = p
      rintro rfl
      rfl
    exact ContMDiffOn.smul_section contMDiffOn_const h1
  · obtain ⟨b, hb, hbo⟩ := h y hy
    have := frame_mem_posSet (o.toFun y) b s hbo
    have key : ∀ w : E1, w = b 0 → (if s then (1 : ℝ) else -1) • w ∈ posSet (o.toFun y) := by
      rintro w rfl
      exact this
    exact key _ (hb 0).2.symm

/-- `e1 ≠ 0`. -/
theorem e1_ne_zero : e1 ≠ 0 := fun h => by
  have := c0_e1
  rw [h, (c0_eq_zero_iff 0).mpr rfl] at this
  exact zero_ne_one this

variable (W) in
/-- A continuous real coordinate on `TW`, linear and injective on each tangent line: what a
`1`-framing `φ` of a `1`-manifold gives on tangent vectors, `v ↦ φ_x(v) ∈ ℝ`. -/
structure TangentCoord [IsManifold (𝓡∂ 1) 1 W] where
  /-- The coordinate. -/
  toFun : TangentBundle (𝓡∂ 1) W → ℝ
  continuous_toFun : Continuous toFun
  map_smul_add : ∀ (x : W) (a : ℝ) (v w : TangentSpace (𝓡∂ 1) x),
    toFun ⟨x, a • v + w⟩ = a * toFun ⟨x, v⟩ + toFun ⟨x, w⟩
  ne_zero : ∀ (x : W) (v : TangentSpace (𝓡∂ 1) x), v ≠ 0 → toFun ⟨x, v⟩ ≠ 0

namespace TangentCoord

variable [IsManifold (𝓡∂ 1) 1 W] (c : TangentCoord W)

/-- A coordinate vanishes on zero vectors. -/
theorem apply_zero (x : W) : c.toFun ⟨x, 0⟩ = 0 := by
  have h := c.map_smul_add x 1 0 0
  rw [smul_zero, add_zero, one_mul] at h
  linarith

/-- A coordinate on a tangent line is the coordinate of `ℝ¹` times its value on `e1`. -/
theorem apply_eq (x : W) (v : TangentSpace (𝓡∂ 1) x) :
    c.toFun ⟨x, v⟩ = c0 v * c.toFun ⟨x, e1⟩ := by
  have h := c.map_smul_add x (c0 v) e1 0
  rw [c.apply_zero, add_zero, add_zero] at h
  convert h using 3
  exact eq_c0_smul v

/-- The value on `e1` is nonzero. -/
theorem apply_e1_ne_zero (x : W) : c.toFun ⟨x, e1⟩ ≠ 0 := c.ne_zero x e1 e1_ne_zero

open scoped Classical in
/-- The orientation of `T_x W` on whose side the coordinate is positive. -/
def orientationAt (x : W) : Orientation ℝ E1 (Fin 1) :=
  if 0 < c.toFun ⟨x, e1⟩ then stdOrientation else -stdOrientation

/-- The sign of `orientationAt` agrees with that of the coordinate. -/
theorem sgn_orientationAt_mul_pos (x : W) : 0 < sgn (c.orientationAt x) * c.toFun ⟨x, e1⟩ := by
  unfold orientationAt
  split_ifs with h
  · rw [sgn, if_pos rfl, one_mul]
    exact h
  · have hn : (-stdOrientation : Orientation ℝ E1 (Fin 1)) ≠ stdOrientation :=
      (Module.Ray.ne_neg_self stdOrientation).symm
    rw [sgn, if_neg hn]
    have := lt_of_le_of_ne (not_lt.mp h) (c.apply_e1_ne_zero x)
    linarith

/-- A vector is on the positive side of `orientationAt` iff the coordinate is positive on it. -/
theorem mem_posSet_iff (x : W) (v : TangentSpace (𝓡∂ 1) x) :
    v ∈ posSet (c.orientationAt x) ↔ 0 < c.toFun ⟨x, v⟩ := by
  have hs := sgn_orientationAt_mul_pos c x
  have h1 := sgn_mul_self (c.orientationAt x)
  have key : c.toFun ⟨x, v⟩ =
      (sgn (c.orientationAt x) * c0 v) * (sgn (c.orientationAt x) * c.toFun ⟨x, e1⟩) := by
    rw [c.apply_eq x v]
    linear_combination (-(c0 v * c.toFun ⟨x, e1⟩)) * h1
  rw [key]
  exact (mul_pos_iff_of_pos_right hs).symm

omit [IsManifold (𝓡∂ 1) 1 W] in
/-- `e.symm x` is linear. -/
theorem symm_smul [IsManifold (𝓡∂ 1) 1 W] {x₀ x : W}
    (hx : x ∈ (trivializationAt E1 (TangentSpace (𝓡∂ 1)) x₀).baseSet) (a : ℝ) (y : E1) :
    (trivializationAt E1 (TangentSpace (𝓡∂ 1)) x₀).symm x (a • y) =
      a • (trivializationAt E1 (TangentSpace (𝓡∂ 1)) x₀).symm x y := by
  rw [← Bundle.Trivialization.linearEquivAt_symm_apply (R := ℝ) _ x hx, map_smul,
    Bundle.Trivialization.linearEquivAt_symm_apply]

/-- (c) The tangent orientation of a coordinate: a basis is positive iff the coordinate is
positive on its vector (locally framed by the trivialisation of `TW` at the point). -/
def toOrientation : TangentOrientation (𝓡∂ 1) W 1 where
  toFun x := c.orientationAt x
  exists_frame x₀ := by
    let e := trivializationAt E1 (TangentSpace (𝓡∂ 1)) x₀
    have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    let k := c.toFun ⟨x₀, e.symm x₀ e1⟩
    let f : W → TangentBundle (𝓡∂ 1) W := fun x => ⟨x, e.symm x (k • e1)⟩
    have hf : ContinuousOn f e.baseSet :=
      e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, mem_univ _⟩
    have hk : 0 < c.toFun (f x₀) := by
      have hne : e.symm x₀ e1 ≠ 0 := by
        rw [← Bundle.Trivialization.linearEquivAt_symm_apply (R := ℝ) _ x₀ hx₀]
        exact (LinearEquiv.map_ne_zero_iff _).mpr e1_ne_zero
      have hk0 : k ≠ 0 := c.ne_zero x₀ _ hne
      have h := c.map_smul_add x₀ k (e.symm x₀ e1) 0
      rw [add_zero, c.apply_zero, add_zero] at h
      show 0 < c.toFun ⟨x₀, e.symm x₀ (k • e1)⟩
      rw [symm_smul hx₀, h]
      exact mul_self_pos.mpr hk0
    have hU : {x | x ∈ e.baseSet ∧ 0 < c.toFun (f x)} ∈ 𝓝 x₀ := by
      have hc : ContinuousAt (fun x => c.toFun (f x)) x₀ :=
        c.continuous_toFun.continuousAt.comp
          (hf.continuousAt (e.open_baseSet.mem_nhds hx₀))
      exact Filter.inter_mem (e.open_baseSet.mem_nhds hx₀) (hc.eventually (lt_mem_nhds hk))
    refine ⟨_, hU, fun _ => f, fun _ => hf.mono fun x hx => hx.1, true, fun x hx => ?_⟩
    have hne : (f x).2 ≠ 0 := fun h0 => by
      have := hx.2
      rw [show f x = ⟨x, 0⟩ from congrArg (TotalSpace.mk x) h0, c.apply_zero] at this
      exact lt_irrefl 0 this
    refine ⟨basisOf (f x).2 hne, fun i => ⟨rfl, basisOf_apply _ _ i⟩, ?_⟩
    exact (basisOf_orientation_iff _ _ hne).trans
      ((c.mem_posSet_iff x _).trans ⟨fun _ => rfl, fun _ => hx.2⟩)

/-- (c) A basis of `T_x W` is positive for `c.toOrientation` iff `c` is positive on it. -/
theorem toOrientation_iff (x : W) (b : Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) x)) :
    b.orientation = c.toOrientation.toFun x ↔ 0 < c.toFun ⟨x, b 0⟩ := by
  rw [← c.mem_posSet_iff]
  exact orientation_eq_iff (c.orientationAt x) b

end TangentCoord

/-- `c0` is continuous. -/
theorem continuous_c0 : Continuous c0 := by
  unfold c0
  fun_prop

/-- Two vectors of `ℝ¹` with the same coordinate are equal. -/
theorem eq_of_c0_eq {v w : E1} (h : c0 v = c0 w) : v = w := by
  rw [eq_c0_smul v, eq_c0_smul w, h]

variable [IsManifold (𝓡∂ 1) 1 W]

/-- The ratio `v / X x` of a tangent vector to a nonzero one, read in any linear chart of `ℝ¹`: a
linear isomorphism `L` of `ℝ¹` leaves `c0 v / c0 w` unchanged. -/
theorem c0_ratio_linear (L : E1 → E1) (hs : ∀ (a : ℝ) v, L (a • v) = a • L v)
    (hL : c0 (L e1) ≠ 0) (v w : E1) : c0 (L v) / c0 (L w) = c0 v / c0 w := by
  have h : ∀ u, c0 (L u) = c0 u * c0 (L e1) := fun u => by
    conv_lhs => rw [eq_c0_smul u, hs, c0_smul]
  rw [h v, h w, mul_div_mul_right _ _ hL]

/-- The coordinate `p ↦ p / X(π p)` of `TW` given by a nowhere-vanishing vector field `X`
(continuity: in the trivialisation at each point both terms are read by the same linear
isomorphism, which cancels). -/
def coordOfField (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) : TangentCoord W where
  toFun p := c0 p.2 / c0 (X p.proj)
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun p₀ => ?_
    let e := trivializationAt E1 (TangentSpace (𝓡∂ 1)) p₀.proj
    have hp₀ : p₀ ∈ e.source := e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt' _)
    have hnum : ContinuousOn (fun p => c0 (e p).2) e.source :=
      continuous_c0.comp_continuousOn (continuous_snd.comp_continuousOn e.continuousOn)
    have hsec : ContinuousOn (fun p : TangentBundle (𝓡∂ 1) W =>
        e (TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) p.proj (X p.proj))) e.source :=
      e.continuousOn.comp (hX.comp (FiberBundle.continuous_proj E1 _)).continuousOn
        fun p hp => e.mem_source.mpr (e.mem_source.mp hp)
    have hden : ContinuousOn (fun p : TangentBundle (𝓡∂ 1) W =>
        c0 (e (TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) p.proj (X p.proj))).2) e.source :=
      continuous_c0.comp_continuousOn (continuous_snd.comp_continuousOn hsec)
    have hs : ∀ p ∈ e.source, ∀ (a : ℝ) (w : E1),
        (e ⟨p.proj, a • w⟩).2 = a • (e ⟨p.proj, w⟩).2 := fun p hp a w =>
      (e.linear ℝ (e.mem_source.mp hp)).map_smul a w
    have hL : ∀ p ∈ e.source, c0 (e ⟨p.proj, e1⟩).2 ≠ 0 := fun p hp h => by
      have hb := e.mem_source.mp hp
      have h1 := e.symm_apply_apply_mk hb e1
      rw [(c0_eq_zero_iff _).mp h, ← Bundle.Trivialization.linearEquivAt_symm_apply (R := ℝ) _ _ hb,
        map_zero] at h1
      exact e1_ne_zero h1.symm
    have heq : ∀ p ∈ e.source, c0 (e p).2 /
        c0 (e (TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) p.proj (X p.proj))).2 =
          c0 p.2 / c0 (X p.proj) := fun p hp => by
      exact c0_ratio_linear (fun w => (e ⟨p.proj, w⟩).2) (hs p hp) (hL p hp) p.2 (X p.proj)
    have hden0 : ∀ p ∈ e.source,
        c0 (e (TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) p.proj (X p.proj))).2 ≠ 0 :=
      fun p hp h0 => by
        have h := heq p hp
        have hX1 : c0 (X p.proj) ≠ 0 := fun h1 => hX0 _ ((c0_eq_zero_iff _).mp h1)
        have hL1 := c0_ratio_linear (fun w => (e ⟨p.proj, w⟩).2) (hs p hp) (hL p hp) (X p.proj)
          (X p.proj)
        rw [div_self hX1] at hL1
        have h2 : c0 (e ⟨p.proj, X p.proj⟩).2 / c0 (e ⟨p.proj, X p.proj⟩).2 = 1 := hL1
        rw [h0, div_zero] at h2
        exact zero_ne_one h2
    have hc := (hnum.div hden hden0).continuousAt (e.open_source.mem_nhds hp₀)
    exact hc.congr (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hp₀) heq)
  map_smul_add x a v w := by
    show c0 (a • v + w) / c0 (X x) = a * (c0 v / c0 (X x)) + c0 w / c0 (X x)
    have h : c0 (a • v + w) = a * c0 v + c0 w := c0_smul_add a v w
    rw [h, add_div, mul_div_assoc]
  ne_zero x v hv := div_ne_zero (fun h => hv ((c0_eq_zero_iff _).mp h))
    (fun h => hX0 x ((c0_eq_zero_iff _).mp h))

/-- The value of `coordOfField` on `(x, v)`. -/
theorem coordOfField_apply (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) (x : W) (v : TangentSpace (𝓡∂ 1) x) :
    (coordOfField X hX hX0).toFun ⟨x, v⟩ = c0 v / c0 (X x) := rfl

/-- The coordinate of a field is positive on the field. -/
theorem coordOfField_self (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) (x : W) : (coordOfField X hX hX0).toFun ⟨x, X x⟩ = 1 :=
  div_self fun h => hX0 x ((c0_eq_zero_iff _).mp h)

/-- (b) For a field positive for `o`, the coordinate is positive exactly on the vectors positive
for `o`. -/
theorem coordOfField_pos_iff (o : TangentOrientation (𝓡∂ 1) W 1)
    (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) (hpos : ∀ x, X x ∈ tangentPos o x) (x : W)
    (v : TangentSpace (𝓡∂ 1) x) :
    0 < (coordOfField X hX hX0).toFun ⟨x, v⟩ ↔ v ∈ tangentPos o x := by
  rw [coordOfField_apply]
  have hs := sgn_ne_zero (o.toFun x)
  have hp : 0 < sgn (o.toFun x) * c0 (X x) := hpos x
  rw [← mul_div_mul_left (c0 v) (c0 (X x)) hs]
  exact div_pos_iff_of_pos_right hp

/-- A tangent orientation is determined by its orientations of the tangent lines. -/
theorem tangentOrientation_ext {o o' : TangentOrientation (𝓡∂ 1) W 1}
    (h : o.toFun = o'.toFun) : o = o' := by
  cases o
  cases o'
  cases h
  rfl

/-- (d), first round trip: orientation → positive field → coordinate → orientation is the
identity. -/
theorem toOrientation_coordOfField (o : TangentOrientation (𝓡∂ 1) W 1)
    (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) (hpos : ∀ x, X x ∈ tangentPos o x) :
    (coordOfField X hX hX0).toOrientation = o := by
  refine tangentOrientation_ext (funext fun x => ?_)
  let b : Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) x) := basisOf (X x) (hX0 x)
  have h1 : b.orientation = o.toFun x := basisOf_orientation (hpos x)
  have h2 : b.orientation = (coordOfField X hX hX0).toOrientation.toFun x := by
    rw [TangentCoord.toOrientation_iff]
    have hb : b 0 = X x := basisOf_apply _ _ 0
    rw [hb, coordOfField_self]
    exact one_pos
  exact h2.symm.trans h1

/-- (d), second round trip: coordinate → orientation → positive field → coordinate returns the
coordinate up to a positive continuous function of the base point: `c' = f · c`, `f > 0`. -/
theorem coordOfField_toOrientation (c : TangentCoord W) (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) (hpos : ∀ x, X x ∈ tangentPos c.toOrientation x) :
    ∃ f : W → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
      ∀ x (v : TangentSpace (𝓡∂ 1) x),
        (coordOfField X hX hX0).toFun ⟨x, v⟩ = f x * c.toFun ⟨x, v⟩ := by
  have hcX : ∀ x, 0 < c.toFun ⟨x, X x⟩ := fun x => (c.mem_posSet_iff x (X x)).mp (hpos x)
  refine ⟨fun x => 1 / c.toFun ⟨x, X x⟩,
    continuous_const.div (c.continuous_toFun.comp hX) fun x => (hcX x).ne',
    fun x => one_div_pos.mpr (hcX x), fun x v => ?_⟩
  show c0 v / c0 (X x) = 1 / c.toFun ⟨x, X x⟩ * c.toFun ⟨x, v⟩
  rw [c.apply_eq x v, c.apply_eq x (X x)]
  have hk := c.apply_e1_ne_zero x
  rw [one_div_mul_eq_div, mul_div_mul_right _ _ hk]

/-- `(w / u) u = w` in `ℝ¹`, for `u ≠ 0`, read through `e1`. -/
theorem ratio_smul_cancel (w u : E1) (hu : c0 u ≠ 0) : c0 ((c0 w / c0 u) • e1) • u = w := by
  apply eq_of_c0_eq
  rw [c0_smul, c0_smul, c0_e1, mul_one, div_mul_cancel₀ _ hu]

/-- `((r₀ u) / u) e1 = r` in `ℝ¹`, for `u ≠ 0`. -/
theorem smul_ratio_cancel (r u : E1) (hu : c0 u ≠ 0) : (c0 (c0 r • u) / c0 u) • e1 = r := by
  rw [c0_smul, mul_div_assoc, div_self hu, mul_one]
  exact (eq_c0_smul r).symm

/-- (b) The global trivialisation `TW ≃ₜ W × ℝ¹`, `v ↦ (x, (v / X x) e1)`, of a nowhere-vanishing
continuous field `X`; its inverse is `(x, r) ↦ r₀ X x`. -/
def homeomorphOfField (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) : TangentBundle (𝓡∂ 1) W ≃ₜ W × E1 where
  toFun p := (p.proj, (coordOfField X hX hX0).toFun p • e1)
  invFun q := ⟨q.1, c0 q.2 • X q.1⟩
  left_inv p := by
    obtain ⟨x, v⟩ := p
    have hX1 : c0 (X x) ≠ 0 := fun h => hX0 x ((c0_eq_zero_iff _).mp h)
    exact congrArg (TotalSpace.mk x) (ratio_smul_cancel v (X x) hX1)
  right_inv q := by
    obtain ⟨x, r⟩ := q
    have hX1 : c0 (X x) ≠ 0 := fun h => hX0 x ((c0_eq_zero_iff _).mp h)
    exact Prod.ext rfl (smul_ratio_cancel r (X x) hX1)
  continuous_toFun :=
    (FiberBundle.continuous_proj E1 _).prodMk
      ((coordOfField X hX hX0).continuous_toFun.smul continuous_const)
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun q₀ => ?_
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuous_fst.continuousAt, ?_⟩
    let e := trivializationAt E1 (TangentSpace (𝓡∂ 1)) q₀.1
    have hq₀ : q₀.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
    have hsec : ContinuousAt (fun q : W × E1 =>
        (e (TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) q.1 (X q.1))).2) q₀ :=
      continuous_snd.continuousAt.comp
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr hq₀))).comp
          (hX.comp continuous_fst).continuousAt)
    have hR : ContinuousAt (fun q : W × E1 =>
        c0 q.2 • (e (TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) q.1 (X q.1))).2) q₀ :=
      (continuous_c0.comp continuous_snd).continuousAt.smul hsec
    refine hR.congr (Filter.eventuallyEq_of_mem
      (continuous_fst.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hq₀))
      fun q hq => ?_)
    exact ((e.linear ℝ hq).map_smul (c0 q.2) (X q.1)).symm

/-- (b) The global linear trivialisation of `TW` given by a nowhere-vanishing continuous field
(a framing of `TW` in the sense of `Bundle.Framing`). -/
def tangentFramingOfField (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) : Bundle.Framing ℝ E1 (TangentSpace (𝓡∂ 1) : W → Type) :=
  Bundle.Framing.ofHomeomorph (homeomorphOfField X hX hX0) (fun _ => rfl) fun b =>
    { map_add := fun v w => by
        have h := (coordOfField X hX hX0).map_smul_add b 1 v w
        rw [one_smul, one_mul] at h
        show (coordOfField X hX hX0).toFun ⟨b, v + w⟩ • e1 =
          (coordOfField X hX hX0).toFun ⟨b, v⟩ • e1 + (coordOfField X hX hX0).toFun ⟨b, w⟩ • e1
        rw [h, add_smul]
      map_smul := fun a v => by
        have h := (coordOfField X hX hX0).map_smul_add b a v 0
        rw [add_zero, TangentCoord.apply_zero, add_zero] at h
        show (coordOfField X hX hX0).toFun ⟨b, a • v⟩ • e1 =
          a • (coordOfField X hX hX0).toFun ⟨b, v⟩ • e1
        rw [h, mul_smul] }

/-- The value of `tangentFramingOfField` on `(x, v)`. -/
theorem tangentFramingOfField_apply (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) (x : W) (v : TangentSpace (𝓡∂ 1) x) :
    (tangentFramingOfField X hX hX0).toTrivialization ⟨x, v⟩ = (x, (c0 v / c0 (X x)) • e1) :=
  rfl

/-- (b) The framing of `ℝᵏ ⊕ TW` (the shape of the data of a `1`-framing) given by a
nowhere-vanishing continuous field: the identity on `ℝᵏ`, `tangentFramingOfField` on `TW`. -/
def framingOfField (k : ℕ) (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) :
    Bundle.Framing ℝ (EuclideanSpace ℝ (Fin k) × E1)
      (Bundle.Trivial W (EuclideanSpace ℝ (Fin k)) ×ᵇ TangentSpace (𝓡∂ 1)) :=
  haveI := (tangentFramingOfField X hX hX0).isLinear
  { toTrivialization := (Bundle.Trivial.trivialization W (EuclideanSpace ℝ (Fin k))).prod
      (tangentFramingOfField X hX hX0).toTrivialization
    baseSet_eq_univ := by
      rw [Bundle.Trivialization.prod_baseSet, (tangentFramingOfField X hX hX0).baseSet_eq_univ,
        Bundle.Trivial.trivialization_baseSet, univ_inter]
    isLinear := inferInstance }

/-- (b) `framingOfField` on a tangent vector `(0, v)`: `(0, (v / X x) e1)`; positive on the
vectors positive for `o` when `X` is (`coordOfField_pos_iff`). -/
theorem framingOfField_apply (k : ℕ) (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) (x : W) (v : TangentSpace (𝓡∂ 1) x) :
    ((framingOfField k X hX hX0).toTrivialization ⟨x, (0, v)⟩).2 =
      (0, (coordOfField X hX hX0).toFun ⟨x, v⟩ • e1) :=
  rfl

/-- The vector `(0, v)` of `ℝᵏ ⊕ TW` over the base point of `v`. -/
def inrTangent (k : ℕ) (p : TangentBundle (𝓡∂ 1) W) :
    TotalSpace (EuclideanSpace ℝ (Fin k) × E1)
      (Bundle.Trivial W (EuclideanSpace ℝ (Fin k)) ×ᵇ TangentSpace (𝓡∂ 1)) :=
  ⟨p.proj, (0, p.2)⟩

/-- `v ↦ (0, v)` is continuous. -/
theorem continuous_inrTangent (k : ℕ) : Continuous (inrTangent (W := W) k) := by
  rw [(FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin k))
    (Bundle.Trivial W (EuclideanSpace ℝ (Fin k))) E1 (TangentSpace (𝓡∂ 1))).continuous_iff]
  apply Continuous.prodMk _ continuous_id
  rw [(Bundle.Trivial.isInducing_toProd W (EuclideanSpace ℝ (Fin k))).continuous_iff]
  exact (FiberBundle.continuous_proj E1 _).prodMk continuous_const

/-- The linear form `v ↦ ℓ (φ_x (0, v))` on `T_x W` of a framing `φ` of `ℝᵏ ⊕ TW`. -/
def framingForm {k : ℕ} (φ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin k) × E1)
      (Bundle.Trivial W (EuclideanSpace ℝ (Fin k)) ×ᵇ TangentSpace (𝓡∂ 1)))
    (ℓ : (EuclideanSpace ℝ (Fin k) × E1) →ₗ[ℝ] ℝ) (x : W) :
    TangentSpace (𝓡∂ 1) x →ₗ[ℝ] ℝ :=
  haveI := φ.isLinear
  ℓ ∘ₗ (φ.toTrivialization.linearEquivAt ℝ x (φ.baseSet_eq_univ ▸ mem_univ x)).toLinearMap ∘ₗ
    LinearMap.inr ℝ (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡∂ 1) x)

/-- The value of `framingForm`. -/
theorem framingForm_apply {k : ℕ} (φ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin k) × E1)
      (Bundle.Trivial W (EuclideanSpace ℝ (Fin k)) ×ᵇ TangentSpace (𝓡∂ 1)))
    (ℓ : (EuclideanSpace ℝ (Fin k) × E1) →ₗ[ℝ] ℝ) (x : W) (v : TangentSpace (𝓡∂ 1) x) :
    framingForm φ ℓ x v = ℓ (φ.toTrivialization (inrTangent k ⟨x, v⟩)).2 :=
  rfl

/-- (c) The coordinate `v ↦ ℓ (φ_x (0, v))` of a framing `φ` of `ℝᵏ ⊕ TW` read by an injective
linear functional `ℓ` (for `k = 0`, the coordinate sum of `ℝ⁰ × ℝ¹`). -/
def coordOfFraming {k : ℕ} (φ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin k) × E1)
      (Bundle.Trivial W (EuclideanSpace ℝ (Fin k)) ×ᵇ TangentSpace (𝓡∂ 1)))
    (ℓ : (EuclideanSpace ℝ (Fin k) × E1) →ₗ[ℝ] ℝ) (hℓ : Function.Injective ℓ) :
    TangentCoord W where
  toFun p := ℓ (φ.toTrivialization (inrTangent k p)).2
  continuous_toFun :=
    (LinearMap.continuous_of_finiteDimensional ℓ).comp
      (continuous_snd.comp (φ.continuous_toTrivialization.comp (continuous_inrTangent k)))
  map_smul_add x a v w := by
    rw [← framingForm_apply, ← framingForm_apply, ← framingForm_apply, map_add, map_smul,
      smul_eq_mul]
  ne_zero x v hv := by
    rw [← framingForm_apply]
    intro h
    have := φ.isLinear
    have h1 : ℓ ((φ.toTrivialization.linearEquivAt ℝ x (φ.baseSet_eq_univ ▸ mem_univ x))
        (0, v)) = ℓ 0 := h.trans (map_zero ℓ).symm
    have h2 := (LinearEquiv.map_eq_zero_iff _).mp (hℓ h1)
    exact hv (congrArg Prod.snd h2)

/-- (c) A basis of `T_x W` is positive for the orientation of a framing iff `ℓ (φ_x (0, b₀)) > 0`.
-/
theorem coordOfFraming_toOrientation_iff {k : ℕ}
    (φ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin k) × E1)
      (Bundle.Trivial W (EuclideanSpace ℝ (Fin k)) ×ᵇ TangentSpace (𝓡∂ 1)))
    (ℓ : (EuclideanSpace ℝ (Fin k) × E1) →ₗ[ℝ] ℝ) (hℓ : Function.Injective ℓ) (x : W)
    (b : Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) x)) :
    b.orientation = (coordOfFraming φ ℓ hℓ).toOrientation.toFun x ↔
      0 < ℓ (φ.toTrivialization ⟨x, (0, b 0)⟩).2 :=
  TangentCoord.toOrientation_iff _ x b

/-- The coordinate of `framingOfField`, read by `ℓ` with `ℓ (0, e1) = 1`, is `coordOfField`. -/
theorem coordOfFraming_framingOfField {k : ℕ} (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) (ℓ : (EuclideanSpace ℝ (Fin k) × E1) →ₗ[ℝ] ℝ)
    (hℓ : Function.Injective ℓ) (hℓ1 : ℓ (0, e1) = 1) (p : TangentBundle (𝓡∂ 1) W) :
    (coordOfFraming (framingOfField k X hX hX0) ℓ hℓ).toFun p =
      (coordOfField X hX hX0).toFun p := by
  obtain ⟨x, v⟩ := p
  show ℓ ((framingOfField k X hX hX0).toTrivialization ⟨x, (0, v)⟩).2 = _
  rw [framingOfField_apply]
  have h : ((0 : EuclideanSpace ℝ (Fin k)), (coordOfField X hX hX0).toFun ⟨x, v⟩ • e1) =
      (coordOfField X hX hX0).toFun ⟨x, v⟩ • ((0 : EuclideanSpace ℝ (Fin k)), e1) :=
    Prod.ext (smul_zero _).symm rfl
  rw [h, map_smul, hℓ1, smul_eq_mul, mul_one]

/-- (d) on framings: orientation → positive field → framing of `ℝᵏ ⊕ TW` → orientation is the
identity, for any injective `ℓ` with `ℓ (0, e1) = 1`. -/
theorem toOrientation_framingOfField {k : ℕ} (o : TangentOrientation (𝓡∂ 1) W 1)
    (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) (hpos : ∀ x, X x ∈ tangentPos o x)
    (ℓ : (EuclideanSpace ℝ (Fin k) × E1) →ₗ[ℝ] ℝ) (hℓ : Function.Injective ℓ)
    (hℓ1 : ℓ (0, e1) = 1) :
    (coordOfFraming (framingOfField k X hX hX0) ℓ hℓ).toOrientation = o := by
  have h : coordOfFraming (framingOfField k X hX hX0) ℓ hℓ = coordOfField X hX hX0 := by
    cases h1 : coordOfFraming (framingOfField k X hX hX0) ℓ hℓ
    cases h2 : coordOfField X hX hX0
    have := funext (coordOfFraming_framingOfField X hX hX0 ℓ hℓ hℓ1)
    rw [h1, h2] at this
    cases this
    rfl
  rw [h]
  exact toOrientation_coordOfField o X hX hX0 hpos

/-- (d) on framings, second round trip: framing `φ` of `ℝᵏ ⊕ TW` → orientation → positive field
`X` → `framingOfField X`; read on `(0, v)` by `ℓ` (`ℓ (0, e1) = 1`) the new framing is the old one
times a positive continuous function `f` of the base point. -/
theorem framingOfField_toOrientation {k : ℕ}
    (φ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin k) × E1)
      (Bundle.Trivial W (EuclideanSpace ℝ (Fin k)) ×ᵇ TangentSpace (𝓡∂ 1)))
    (ℓ : (EuclideanSpace ℝ (Fin k) × E1) →ₗ[ℝ] ℝ) (hℓ : Function.Injective ℓ)
    (hℓ1 : ℓ (0, e1) = 1) (X : (x : W) → TangentSpace (𝓡∂ 1) x)
    (hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x))
    (hX0 : ∀ x, X x ≠ 0) (hpos : ∀ x, X x ∈ tangentPos (coordOfFraming φ ℓ hℓ).toOrientation x) :
    ∃ f : W → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧ ∀ x (v : TangentSpace (𝓡∂ 1) x),
      ℓ ((framingOfField k X hX hX0).toTrivialization ⟨x, (0, v)⟩).2 =
        f x * ℓ (φ.toTrivialization ⟨x, (0, v)⟩).2 := by
  obtain ⟨f, hf, hf0, hfe⟩ := coordOfField_toOrientation (coordOfFraming φ ℓ hℓ) X hX hX0 hpos
  exact ⟨f, hf, hf0, fun x v =>
    (coordOfFraming_framingOfField X hX hX0 ℓ hℓ hℓ1 ⟨x, v⟩).trans (hfe x v)⟩

/-- (a) + (b) On a σ-compact Hausdorff `𝓡∂ 1`-manifold every tangent orientation `o` comes from a
framing `φ` of `ℝᵏ ⊕ TW`: `φ_x (0, v) = (0, r e1)` with `r > 0` iff `v` is positive for `o`;
equivalently a basis `b` of `T_x W` is positive for `o` iff `φ_x (0, b₀)` has positive
`ℝ¹`-coordinate. -/
theorem exists_framing_of_orientation [IsManifold (𝓡∂ 1) ∞ W] [T2Space W] [SigmaCompactSpace W]
    (k : ℕ) (o : TangentOrientation (𝓡∂ 1) W 1) :
    ∃ φ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin k) × E1)
        (Bundle.Trivial W (EuclideanSpace ℝ (Fin k)) ×ᵇ TangentSpace (𝓡∂ 1)),
      (∀ x (v : TangentSpace (𝓡∂ 1) x), (φ.toTrivialization ⟨x, (0, v)⟩).2.1 = 0 ∧
        (0 < c0 (φ.toTrivialization ⟨x, (0, v)⟩).2.2 ↔ v ∈ tangentPos o x)) ∧
      ∀ x (b : Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) x)),
        b.orientation = o.toFun x ↔ 0 < c0 (φ.toTrivialization ⟨x, (0, b 0)⟩).2.2 := by
  obtain ⟨X, hpos⟩ := exists_positive_field o
  have hX : Continuous fun x => TotalSpace.mk' E1 (E := TangentSpace (𝓡∂ 1)) x (X x) :=
    X.contMDiff.continuous
  have hX0 : ∀ x, X x ≠ 0 := fun x => ne_zero_of_mem_posSet (hpos x)
  have hv : ∀ x (v : TangentSpace (𝓡∂ 1) x),
      (0 < c0 ((framingOfField k X hX hX0).toTrivialization ⟨x, (0, v)⟩).2.2 ↔
        v ∈ tangentPos o x) := fun x v => by
    rw [framingOfField_apply, c0_smul, c0_e1, mul_one]
    exact coordOfField_pos_iff o X hX hX0 hpos x v
  refine ⟨framingOfField k X hX hX0, fun x v => ⟨rfl, hv x v⟩, fun x b => ?_⟩
  exact (orientation_eq_iff (o.toFun x) b).trans (hv x (b 0)).symm

end FramedOneTransfer
