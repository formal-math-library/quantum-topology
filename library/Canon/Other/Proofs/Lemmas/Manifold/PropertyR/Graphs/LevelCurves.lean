import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.UnitSpeedCurve
import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A regular level on the sphere off finitely many points

A regular zero set in the round sphere that is closed away from finitely many points becomes a
closed curve in four-space when it is lifted by the reciprocal of the product of the squared
distances to these points. So each of its points is on a curve of unit speed, defined on the line,
whose image is a component.

## Main definitions

* `Canon.PropertyR.PuncturedLevel`: the data of such a zero set.
* `Canon.PropertyR.PuncturedLevel.curves`: its lift.

## Main results

* `Canon.PropertyR.PuncturedLevel.isSubmanifold_curves`
* `Canon.PropertyR.PuncturedLevel.isClosed_curves`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped ContDiff RealInnerProductSpace

namespace Canon.PropertyR

/-- Space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- A function on a cone, constant along rays, whose zero set in the sphere is regular and is
closed up to finitely many points off it. -/
structure PuncturedLevel (ι : Type*) [Fintype ι] where
  /-- The points left out. -/
  centre : ι → Sphere2
  /-- The cone on which the function is used. -/
  dom : Set (EuclideanSpace ℝ (Fin 3))
  /-- The function. -/
  level : EuclideanSpace ℝ (Fin 3) → ℝ
  isOpen_dom : IsOpen dom
  smul_mem : ∀ x ∈ dom, ∀ s : ℝ, 0 < s → s • x ∈ dom
  level_smul : ∀ x ∈ dom, ∀ s : ℝ, 0 < s → level (s • x) = level x
  contDiffOn : ContDiffOn ℝ ∞ level dom
  regular : ∀ x : Sphere2, x.1 ∈ dom → level x.1 = 0 → fderiv ℝ level x.1 ≠ 0
  centre_notMem : ∀ i, ¬((centre i).1 ∈ dom ∧ level (centre i).1 = 0)
  isClosed_union : IsClosed ({x : Sphere2 | x.1 ∈ dom ∧ level x.1 = 0} ∪ range centre)

namespace PuncturedLevel

variable {ι : Type*} [Fintype ι] (Z : PuncturedLevel ι)

/-- The zero set in the sphere. -/
def zeros : Set Sphere2 := {x | x.1 ∈ Z.dom ∧ Z.level x.1 = 0}

/-- The product of the squared distances to the points left out. -/
def depth (x : E₃) : ℝ := ∏ i, ‖x - (Z.centre i).1‖ ^ 2

theorem contDiff_depth : ContDiff ℝ ∞ Z.depth :=
  contDiff_prod fun _ _ => (contDiff_id.sub contDiff_const).norm_sq ℝ

theorem depth_nonneg (x : E₃) : 0 ≤ Z.depth x := Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem depth_eq_zero_iff (x : E₃) : Z.depth x = 0 ↔ ∃ i, x = (Z.centre i).1 := by
  simp [depth, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem depth_pos {x : Sphere2} (hx : x ∈ Z.zeros) : 0 < Z.depth x.1 := by
  refine (Z.depth_nonneg _).lt_of_ne fun h => ?_
  obtain ⟨i, hi⟩ := (Z.depth_eq_zero_iff _).1 h.symm
  exact Z.centre_notMem i (by rw [← hi]; exact hx)

/-- The first three coordinates. -/
def flatten : E₄ →L[ℝ] E₃ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q 0, q 1, q 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r q => by ext i; fin_cases i <;> simp }

theorem flatten_apply (q : E₄) : flatten q = !₂[q 0, q 1, q 2] := rfl

/-- A point of space raised by the reciprocal of the depth. -/
def lift (x : E₃) : E₄ := !₂[x 0, x 1, x 2, (Z.depth x)⁻¹]

@[simp] theorem flatten_lift (x : E₃) : flatten (Z.lift x) = x := by
  ext i
  fin_cases i <;> simp [flatten_apply, lift]

@[simp] theorem lift_three (x : E₃) : Z.lift x 3 = (Z.depth x)⁻¹ := by simp [lift]

theorem continuousOn_lift : ContinuousOn (fun x : Sphere2 => Z.lift x.1) Z.zeros := by
  have hd : ContinuousOn (fun x : Sphere2 => (Z.depth x.1)⁻¹) Z.zeros :=
    (Z.contDiff_depth.continuous.comp continuous_subtype_val).continuousOn.inv₀
      fun x hx => (Z.depth_pos hx).ne'
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  all_goals first
    | exact hd
    | exact ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).continuousOn

/-- The lift of the zero set. -/
def curves : Set E₄ := (fun x : Sphere2 => Z.lift x.1) '' Z.zeros

theorem mem_curves_iff (q : E₄) :
    q ∈ Z.curves ↔ ∃ x ∈ Z.zeros, flatten q = x.1 ∧ q 3 * Z.depth x.1 = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp, by simp [(Z.depth_pos hx).ne']⟩
  · rintro ⟨x, hx, h1, h2⟩
    refine ⟨x, hx, ?_⟩
    have h3 : q 3 = (Z.depth x.1)⁻¹ := eq_inv_of_mul_eq_one_left h2
    ext i
    have he := congrFun (congrArg WithLp.ofLp h1)
    have e0 := he 0
    have e1 := he 1
    have e2 := he 2
    simp [flatten_apply] at e0 e1 e2
    fin_cases i <;> simp [lift, e0, e1, e2, h3]

/-- The lift is closed. -/
theorem isClosed_curves : IsClosed Z.curves := by
  have hC : IsClosed (Subtype.val '' (Z.zeros ∪ range Z.centre)) :=
    (Z.isClosed_union.isCompact.image continuous_subtype_val).isClosed
  have h : Z.curves = flatten ⁻¹' (Subtype.val '' (Z.zeros ∪ range Z.centre)) ∩
      {q | q 3 * Z.depth (flatten q) = 1} := by
    ext q
    rw [mem_curves_iff]
    constructor
    · rintro ⟨x, hx, h1, h2⟩
      exact ⟨⟨x, Or.inl hx, h1.symm⟩, by rw [mem_ofPred_eq, h1]; exact h2⟩
    · rintro ⟨⟨x, hx, h1⟩, h2⟩
      rw [mem_ofPred_eq, ← h1] at h2
      rcases hx with hx | ⟨i, rfl⟩
      · exact ⟨x, hx, h1.symm, h2⟩
      · simp [(Z.depth_eq_zero_iff _).2 ⟨i, rfl⟩] at h2
  rw [h]
  exact (hC.preimage flatten.continuous).inter (isClosed_eq
    ((PiLp.continuous_apply 2 _ _).mul (Z.contDiff_depth.continuous.comp flatten.continuous))
    continuous_const)

/-- The function is constant along the rays. -/
theorem fderiv_level_self {x : E₃} (hx : x ∈ Z.dom) : fderiv ℝ Z.level x x = 0 := by
  have hd : DifferentiableAt ℝ Z.level x :=
    (Z.contDiffOn.differentiableOn (by simp)).differentiableAt (Z.isOpen_dom.mem_nhds hx)
  have h1 : HasDerivAt (fun s : ℝ => Z.level (s • x)) (fderiv ℝ Z.level x x) 1 := by
    have := hd.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt_of_eq (f := fun s : ℝ => s • x) 1 this
      (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x) (one_smul ℝ x).symm
  refine h1.unique ((hasDerivAt_const (1 : ℝ) (Z.level x)).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds zero_lt_one] with s hs
  exact Z.level_smul x hx s hs

/-- The differential at a zero lives on the tangent plane: a direction across the zero set. -/
theorem exists_tangent_ne {x : Sphere2} (hx : x ∈ Z.zeros) :
    ∃ g : E₃, g ≠ 0 ∧ ⟪x.1, g⟫ = 0 ∧ ∀ u, fderiv ℝ Z.level x.1 u = ⟪g, u⟫ := by
  set g := (InnerProductSpace.toDual ℝ E₃).symm (fderiv ℝ Z.level x.1)
  have hg : ∀ u, fderiv ℝ Z.level x.1 u = ⟪g, u⟫ := fun u =>
    InnerProductSpace.toDual_symm_apply.symm
  refine ⟨g, fun h => Z.regular x hx.1 hx.2 (ContinuousLinearMap.ext fun u => ?_), ?_, hg⟩
  · rw [hg, h]; simp
  · rw [real_inner_comm, ← hg]; exact Z.fderiv_level_self hx.1

/-- The lift is a submanifold of dimension one. -/
theorem isSubmanifold_curves : IsSubmanifold 1 Z.curves := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, hg0, hxg, hg⟩ := Z.exists_tangent_ne hx
  set v := normalVector x.1 g
  have hx0 : x.1 ≠ 0 := fun h => by simpa [h] using x.2
  have hng : ∀ c : ℝ, g ≠ c • x.1 := fun c hc => hg0 <| by
    have : c = 0 := by simpa [hc, inner_smul_right, real_inner_self_eq_norm_sq] using hxg
    rw [hc, this, zero_smul]
  set q₀ := Z.lift x.1
  -- the three equations of the lift and the coordinate along it
  let Φ : E₄ → E₄ := fun q => !₂[Z.level (flatten q), ⟪flatten q, flatten q⟫ - 1,
    q 3 * Z.depth (flatten q) - 1, ⟪v, flatten q⟫]
  set W : Set E₄ := flatten ⁻¹' Z.dom
  have hW : IsOpen W := Z.isOpen_dom.preimage flatten.continuous
  have hqW : q₀ ∈ W := by simpa [W, q₀] using hx.1
  have hco : ∀ i : Fin 4, ContDiff ℝ ∞ fun q : E₄ => q i := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).contDiff
  have hΦ : ContDiffOn ℝ ∞ Φ W := by
    refine (contDiffOn_piLp _).2 fun i => ?_
    fin_cases i
    · exact (Z.contDiffOn.comp flatten.contDiff.contDiffOn fun q hq => hq).congr fun q _ => by
        simp [Φ]
    · exact ((flatten.contDiff.inner ℝ flatten.contDiff).sub
        (contDiff_const (c := (1 : ℝ)))).contDiffOn.congr fun q _ => by simp [Φ]
    · exact (((hco 3).mul (Z.contDiff_depth.comp flatten.contDiff)).sub
        (contDiff_const (c := (1 : ℝ)))).contDiffOn.congr fun q _ => by simp [Φ]
    · exact ((contDiff_const (c := v)).inner ℝ flatten.contDiff).contDiffOn.congr fun q _ => by
        simp [Φ]
  have hΦat : ∀ q ∈ W, ContDiffAt ℝ ∞ Φ q := fun q hq => hΦ.contDiffAt (hW.mem_nhds hq)
  have hinj : Injective (fderiv ℝ Φ q₀) := by
    have hd := ((hΦat q₀ hqW).differentiableAt (by simp)).hasFDerivAt
    have hc : ∀ i : Fin 4, HasFDerivAt (fun q => Φ q i)
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ Φ q₀)) q₀ := fun i =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp q₀ hd
    have hlev : HasFDerivAt Z.level (fderiv ℝ Z.level x.1) (flatten q₀) := by
      simpa [q₀] using ((Z.contDiffOn.differentiableOn (by simp)).differentiableAt
        (Z.isOpen_dom.mem_nhds hx.1)).hasFDerivAt
    have h0 : HasFDerivAt (fun q => Φ q 0) ((fderiv ℝ Z.level x.1).comp flatten) q₀ := by
      simpa [Φ, Function.comp_def] using hlev.comp q₀ flatten.hasFDerivAt
    have h1 := ((flatten.hasFDerivAt (x := q₀)).inner ℝ (flatten.hasFDerivAt (x := q₀))).sub_const 1
    have h2 := (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 3).hasFDerivAt (x := q₀)).mul
      (((Z.contDiff_depth.differentiable (by simp)) _).hasFDerivAt.comp q₀
        (flatten.hasFDerivAt (x := q₀)))).sub_const 1
    have h3 := (hasFDerivAt_const v q₀).inner ℝ (flatten.hasFDerivAt (x := q₀))
    have e0 := (hc 0).unique h0
    have e1 := (hc 1).unique (by simpa [Φ] using h1)
    have e2 := (hc 2).unique (by simpa [Φ, Function.comp_def, Pi.mul_def] using h2)
    have e3 := (hc 3).unique (by simpa [Φ] using h3)
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have a0 := congrArg (fun T => T u) e0
    have a1 := congrArg (fun T => T u) e1
    have a2 := congrArg (fun T => T u) e2
    have a3 := congrArg (fun T => T u) e3
    simp [hu, q₀, hg, fderivInnerCLM_apply] at a0 a1 a2 a3
    set w := flatten u with hw
    have hw0 : w = 0 := by
      obtain ⟨a, b, c, habc⟩ : ∃ a b c : ℝ, w = a • x.1 + b • g + c • v := by
        have hi : LinearIndependent ℝ ![x.1, g, v] := by
          refine Fintype.linearIndependent_iff.2 fun k hk => ?_
          rw [Fin.sum_univ_three] at hk
          obtain ⟨h0, h1, h2⟩ := frame_independent hx0 hng hk
          intro i; fin_cases i <;> assumption
        have hs : w ∈ Submodule.span ℝ (range ![x.1, g, v]) := by
          rw [hi.span_eq_top_of_card_eq_finrank (by simp)]; trivial
        obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hs
        exact ⟨k 0, k 1, k 2, by rw [← hk, Fin.sum_univ_three]; rfl⟩
      have hp1 : ⟪x.1, w⟫ = 0 := by linarith [real_inner_comm x.1 w]
      have : ⟪w, w⟫ = 0 := by
        nth_rewrite 1 [habc]
        rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
        simp [hp1, ← a0, ← a3]
      simpa using this
    rw [hw0] at a2
    simp [(Z.depth_pos hx).ne'] at a2
    have he := congrFun (congrArg WithLp.ofLp (hw.symm.trans hw0))
    have k0 := he 0
    have k1 := he 1
    have k2 := he 2
    simp [flatten_apply] at k0 k1 k2
    ext i
    fin_cases i <;> simp [k0, k1, k2, a2]
  -- a local inverse with smooth inverse
  let L : E₄ ≃L[ℝ] E₄ :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ q₀).toLinearMap hinj).toContinuousLinearEquiv
  have hL : HasFDerivAt Φ (L : E₄ →L[ℝ] E₄) q₀ := by
    have hd := ((hΦat q₀ hqW).differentiableAt (by simp)).hasFDerivAt
    exact hd
  let e := (hΦat q₀ hqW).toOpenPartialHomeomorph Φ hL (by simp)
  have he : ⇑e = Φ := (hΦat q₀ hqW).toOpenPartialHomeomorph_coe hL (by simp)
  have hqe : q₀ ∈ e.source := (hΦat q₀ hqW).mem_toOpenPartialHomeomorph_source hL (by simp)
  have hI : IsOpen {T : E₄ →L[ℝ] E₄ | Injective T} := ContinuousLinearMap.isOpen_injective
  let O : Set E₄ := e.source ∩ (W ∩ fderiv ℝ Φ ⁻¹' {T | Injective T})
  have hO : IsOpen O := e.open_source.inter
    ((hΦ.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage hW hI)
  have hqO : q₀ ∈ O := ⟨hqe, hqW, hinj⟩
  let T := e '' O
  have hT : IsOpen T := e.isOpen_image_of_subset_source hO inter_subset_left
  have hsymm : ∀ y ∈ T, e.symm y ∈ O ∧ ContDiffAt ℝ ∞ e.symm y := by
    rintro _ ⟨q, hq, rfl⟩
    rw [e.left_inv hq.1]
    refine ⟨hq, e.contDiffAt_symm (f₀' := (LinearEquiv.ofInjectiveEndo
      (fderiv ℝ Φ q).toLinearMap hq.2.2).toContinuousLinearEquiv) (e.map_source hq.1) ?_ ?_⟩
    · rw [e.left_inv hq.1, he]
      exact ((hΦat q hq.2.1).differentiableAt (by simp)).hasFDerivAt
    · rw [e.left_inv hq.1, he]
      exact hΦat q hq.2.1
  let j : (Fin 1 → ℝ) → E₄ := fun s => !₂[0, 0, 0, s 0]
  have hj : ContDiff ℝ ∞ j := (contDiff_piLp _).2 fun i => by
    fin_cases i <;> simp [j] <;> first | exact contDiff_const | exact contDiff_apply ℝ ℝ 0
  let coord : E₄ → Fin 1 → ℝ := fun q _ => Φ q 3
  have hD : IsOpen (j ⁻¹' T) := hT.preimage hj.continuous
  have hcd : ContDiffOn ℝ ∞ coord W := contDiffOn_pi.2 fun _ => (contDiffOn_piLp _).1 hΦ 3
  have hback : ∀ q ∈ Z.curves, q ∈ W → j (coord q) = Φ q := by
    intro q hq _
    obtain ⟨y, hy, h1, h2⟩ := (Z.mem_curves_iff q).1 hq
    ext i
    fin_cases i <;> simp [j, coord, Φ, h1, hy.2, h2]
  refine ⟨{
    domain := j ⁻¹' T
    source := (O ∩ coord ⁻¹' (j ⁻¹' T))
    param := fun s => e.symm (j s)
    coord := coord
    isOpen_domain := hD
    isOpen_source := (hcd.continuousOn.mono fun q hq => hq.2.1).isOpen_inter_preimage hO hD
    contDiffOn_param := fun s hs => ((hsymm _ hs).2.comp s hj.contDiffAt).contDiffWithinAt
    contDiffOn_coord := hcd.mono fun q hq => hq.1.2.1
    param_mem := fun s hs => by
      obtain ⟨h1, -⟩ := hsymm _ hs
      set q := e.symm (j s) with hq
      have hΦq : Φ q = j s := by
        rw [hq, ← he]
        obtain ⟨q', hq', hq''⟩ := hs
        rw [← hq'', e.left_inv hq'.1]
      have hcq : coord q = s := funext fun i => by
        simp [coord, hΦq, j, Fin.fin_one_eq_zero i]
      refine ⟨(Z.mem_curves_iff q).2 ?_, h1, by rw [mem_preimage, hcq]; exact hs⟩
      have ha := congrFun (congrArg WithLp.ofLp hΦq)
      have b0 := ha 0
      have b1 := ha 1
      have b2 := ha 2
      simp [Φ, j, sub_eq_zero] at b0 b1 b2
      have hn : ‖flatten q‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq]
        simpa using b1
      exact ⟨⟨flatten q, mem_sphere_zero_iff_norm.2 hn⟩, ⟨h1.2.1, b0⟩, rfl, b2⟩
    coord_mem := fun q hq => hq.2
    coord_param := fun s hs => by
      obtain ⟨q', hq', hq''⟩ := hs
      refine funext fun i => ?_
      simp only [coord]
      rw [← he, ← hq'', e.left_inv hq'.1, hq'']
      simp [j, Fin.fin_one_eq_zero i]
    param_coord := fun q hq => by
      show e.symm (j (coord q)) = q
      rw [hback q hq.1 hq.2.1.2.1, ← he, e.left_inv hq.2.1.1] }, hqO, ?_⟩
  show j (coord q₀) ∈ T
  rw [hback q₀ ((Z.mem_curves_iff _).2 ⟨x, hx, by simp [q₀], by
    simp [q₀, (Z.depth_pos hx).ne']⟩) hqW, ← he]
  exact mem_image_of_mem _ hqO

end PuncturedLevel

end Canon.PropertyR

end
