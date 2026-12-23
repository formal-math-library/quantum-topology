import Canon.Lemmas.Port.Manifold.ClosedBall
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Convex bodies as manifolds with boundary

A closed convex set with non-empty interior has its frontier as its manifold boundary. This is
applied to simplices, to the closed disc and to the solid torus.
-/

noncomputable section

namespace Port

open Set Topology Metric WithLp

variable {n : ℕ} [NeZero n] {C : Set (EuclideanSpace ℝ (Fin n))}

/-- A bounded closed convex set with non-empty interior is homeomorphic to the closed ball, its
frontier going to the sphere. -/
theorem exists_homeomorph_closedBall_of_convex (hc : Convex ℝ C) (hC : IsClosed C)
    (hne : (interior C).Nonempty) (hb : Bornology.IsBounded C) :
    ∃ φ : C ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ x : C, ‖(φ x).1‖ = 1 ↔ x.1 ∈ frontier C := by
  obtain ⟨h, -, hcl, hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  rw [hC.closure_eq] at hcl
  refine ⟨(h.image C).trans (Homeomorph.setCongr hcl), fun x ↦ ?_⟩
  rw [← mem_sphere_zero_iff_norm, ← hfr]
  exact h.injective.mem_set_image

/-- A closed convex set with non-empty interior looks near each of its points like the closed
ball, its frontier going to the sphere. -/
theorem exists_closedBall_chart_of_convex (hc : Convex ℝ C) (hC : IsClosed C)
    (hne : (interior C).Nonempty) (x : C) :
    ∃ e : OpenPartialHomeomorph C (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      x ∈ e.source ∧ (‖(e x).1‖ = 1 ↔ x.1 ∈ frontier C) := by
  obtain ⟨a, ha⟩ := hne
  set r := ‖a‖ + ‖x.1‖ + 1 with hr
  let C' := C ∩ closedBall 0 r
  have haC : a ∈ interior C' := by
    rw [interior_inter]
    exact ⟨ha, ball_subset_interior_closedBall (mem_ball_zero_iff.2 (by
      have := norm_nonneg x.1; linarith))⟩
  have hxr : x.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r := mem_ball_zero_iff.2 (by
    have := norm_nonneg a; linarith)
  have hxC' : x.1 ∈ C' := ⟨x.2, ball_subset_closedBall hxr⟩
  obtain ⟨φ, hφ⟩ := exists_homeomorph_closedBall_of_convex
    (hc.inter (convex_closedBall 0 r)) (hC.inter isClosed_closedBall) ⟨a, haC⟩
    (isBounded_closedBall.subset inter_subset_right)
  have h₂ : x.1 ∈ frontier C' ↔ x.1 ∈ frontier C := by
    rw [(hC.inter isClosed_closedBall).frontier_eq, hC.frontier_eq, interior_inter]
    exact ⟨fun h ↦ ⟨x.2, fun h' ↦ h.2 ⟨h', ball_subset_interior_closedBall hxr⟩⟩,
      fun h ↦ ⟨hxC', fun h' ↦ h.2 h'.1⟩⟩
  let U : TopologicalSpace.Opens C :=
    ⟨{y | y.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r}, isOpen_ball.preimage continuous_subtype_val⟩
  have : Nonempty U := ⟨⟨x, hxr⟩⟩
  let j : U → C' := fun z ↦ ⟨z.1.1, z.1.2, ball_subset_closedBall z.2⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict C' _, ?_⟩
    convert (isOpen_ball.preimage continuous_subtype_val :
      IsOpen (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) r : Set C')) using 1
    ext y
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2, fun hy ↦ ⟨⟨⟨y.1, y.2.1⟩, hy⟩, rfl⟩⟩
  let e := (U.openPartialHomeomorphSubtypeCoe this).symm.trans (hj.toOpenPartialHomeomorph j)
  have hxe : x ∈ e.source := by simpa [e, U] using hxr
  have hinv : (U.openPartialHomeomorphSubtypeCoe this).symm x = ⟨x, hxr⟩ :=
    U.2.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv _ (x := (⟨x, hxr⟩ : U))
  have hex : e x = ⟨x.1, hxC'⟩ := by
    simp only [e, OpenPartialHomeomorph.trans_apply,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply, hinv, j]
  refine ⟨e.trans φ.toOpenPartialHomeomorph, by simpa using hxe, ?_⟩
  rw [OpenPartialHomeomorph.trans_apply, hex]
  exact (hφ ⟨x.1, hxC'⟩).trans h₂

/-- The manifold boundary of a closed convex set with non-empty interior is its frontier. -/
theorem mem_manifoldBoundary_convex_iff (hc : Convex ℝ C) (hC : IsClosed C)
    (hne : (interior C).Nonempty) (x : C) :
    x ∈ manifoldBoundary n C ↔ x.1 ∈ frontier C := by
  obtain ⟨e, he, hfr⟩ := exists_closedBall_chart_of_convex hc hC hne x
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e he, mem_manifoldBoundary_closedBall_iff,
    hfr]

/-- The corner simplex of `ℝⁿ`: non-negative coordinates with sum at most one. -/
def cornerSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

/-- The standard simplex as the corner simplex, by forgetting the first coordinate. -/
def stdSimplexHomeomorphCorner : stdSimplex ℝ (Fin (n + 1)) ≃ₜ cornerSimplex n where
  toFun x := ⟨toLp 2 fun i ↦ x.1 i.succ, fun i ↦ x.2.1 _, by
    have h := x.2.2
    rw [Fin.sum_univ_succ] at h
    have := x.2.1 0
    simp only
    linarith⟩
  invFun y := ⟨Fin.cons (1 - ∑ i, y.1 i) fun i ↦ y.1 i,
    Fin.cases (by simpa using y.2.2) (by simpa using y.2.1), by simp [Fin.sum_univ_succ]⟩
  left_inv x := Subtype.ext <| funext <| Fin.cases (by
    have h := x.2.2
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero]
    linarith) (fun i ↦ by simp)
  right_inv y := by
    ext i
    simp
  continuous_toFun := ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦
    (continuous_apply i.succ).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_pi (Fin.cases (by
      simp only [Fin.cons_zero]
      fun_prop) fun i ↦ by
      simp only [Fin.cons_succ]
      fun_prop)).subtype_mk _

theorem isTopologicalManifoldWithBoundary_closedDisc :
    IsTopologicalManifoldWithBoundary 2 ClosedDisc :=
  isTopologicalManifoldWithBoundary_closedBall.of_homeomorph
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z ↦ by simp :
      ClosedDisc ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).symm

/-- The boundary of the solid torus is the torus `S¹ × ∂D²`. -/
theorem mem_manifoldBoundary_solidTorus_iff (p : SolidTorus) :
    p ∈ manifoldBoundary 3 SolidTorus ↔ ‖(p.2 : ℂ)‖ = 1 := by
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := {y | y 1 ^ 2 + y 2 ^ 2 ≤ 1}
  have hZc : IsClosed Z := isClosed_le (by fun_prop) continuous_const
  have hZ : Convex ℝ Z := by
    intro a ha b hb s t hs ht hst
    simp only [Z, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
    obtain rfl : t = 1 - s := by linarith
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a 1 - b 1)),
      mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a 2 - b 2)), mul_le_mul_of_nonneg_left ha hs,
      mul_le_mul_of_nonneg_left hb ht]
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | y 1 ^ 2 + y 2 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hint : ∀ y, y ∈ interior Z ↔ y 1 ^ 2 + y 2 ^ 2 < 1 := by
    intro y
    refine ⟨fun hy ↦ ?_, fun hy ↦
      interior_maximal (t := {y : EuclideanSpace ℝ (Fin 3) | y 1 ^ 2 + y 2 ^ 2 < 1})
        (fun z (hz : z 1 ^ 2 + z 2 ^ 2 < 1) ↦ (hz.le : z 1 ^ 2 + z 2 ^ 2 ≤ 1)) hopen hy⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
    have hcont : ContinuousAt (fun t : ℝ ↦ t • y) 1 := by fun_prop
    have hev := hcont.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds y hε)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 hev
    have h : (1 + δ / 2) • y ∈ Z := hsub (hδ' (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith))
    simp only [Z, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at h
    by_contra! hle
    nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), mul_pos hδ hδ]
  have hdisc : ∀ y : Z, (⟨y.1 1, y.1 2⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun y ↦ by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_mk]
    have h : y.1 1 ^ 2 + y.1 2 ^ 2 ≤ 1 := y.2
    nlinarith
  have hcyl : ∀ q : ℝ × ClosedDisc,
      (toLp 2 ![q.1, (q.2 : ℂ).re, (q.2 : ℂ).im] : EuclideanSpace ℝ (Fin 3)) ∈ Z := fun q ↦ by
    have := mem_closedBall_zero_iff.1 q.2.2
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at this
    simpa [Z, pow_two] using this
  have hc₁ : Continuous fun y : Z ↦ (⟨y.1 1, y.1 2⟩ : ℂ) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).prodMk
        ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val))).congr fun y ↦ by
      apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  let ψ : Z ≃ₜ ℝ × ClosedDisc :=
    { toFun := fun y ↦ (y.1 0, ⟨_, hdisc y⟩)
      invFun := fun q ↦ ⟨_, hcyl q⟩
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun q ↦ by ext <;> rfl
      continuous_toFun := ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).prodMk
        (hc₁.subtype_mk hdisc)
      continuous_invFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
        (continuous_pi (by intro i; fin_cases i <;> simp <;> fun_prop))) hcyl }
  obtain ⟨z, w⟩ := p
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨e, he, heq⟩ := isLocalHomeomorph_circleExp t
  let f := e.prod (OpenPartialHomeomorph.refl ClosedDisc)
  let g := ψ.toOpenPartialHomeomorph.trans f
  have hx : ψ.symm (t, w) ∈ g.source := by simp [g, f, he]
  have hgx : g (ψ.symm (t, w)) = (Circle.exp t, w) := by simp [g, f, heq]
  rw [← hgx, ← OpenPartialHomeomorph.mem_manifoldBoundary_iff g hx,
    mem_manifoldBoundary_convex_iff hZ hZc ⟨0, (hint 0).2 (by simp)⟩, hZc.frontier_eq, mem_sdiff,
    hint, hgx]
  simp only [Subtype.coe_prop, true_and, not_lt, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    Complex.sq_norm, Complex.normSq_apply, one_pow]
  have := mem_closedBall_zero_iff.1 w.2
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at this
  show 1 ≤ (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 ↔ _
  constructor <;> intro h <;> nlinarith

end Port
