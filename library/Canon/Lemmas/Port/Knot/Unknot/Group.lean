import Canon.Lemmas.Port.Notions.Knot.Sphere.KnotGroup
import Canon.Lemmas.Port.Notions.Knot.Unknot
import Canon.Lemmas.Port.Knot.StandardTube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The group of the trivial knot is cyclic

The complement of a great circle is an open solid torus, and every loop in `S¹ × ℂ` is homotopic
to a power of the core.
-/

noncomputable section

open scoped unitInterval
open Real

namespace Port

/-- The universal covering `ℝ × ℂ → S¹ × ℂ`. -/
def torusUnroll : C(ℝ × ℂ, Circle × ℂ) := ⟨fun p => (Circle.exp p.1, p.2), by fun_prop⟩

lemma torusUnroll_base (k : ℤ) : torusUnroll (2 * π * k, 0) = (1, 0) := by
  refine Prod.ext ?_ rfl
  show Circle.exp (2 * π * k) = 1
  rw [mul_comm]
  exact Circle.exp_int_mul_two_pi k

/-- The loop that runs `k` times along the core of `S¹ × ℂ`. -/
def coreLoop (k : ℤ) : Path ((1, 0) : Circle × ℂ) (1, 0) where
  toFun t := torusUnroll (2 * π * k * t, 0)
  source' := by simp [torusUnroll]
  target' := by simpa using torusUnroll_base k

/-- A loop with a lift from the origin to `(2πk, 0)` is in the class of the `k`-fold core. -/
lemma mk_eq_coreLoop {k : ℤ} (p : Path ((1, 0) : Circle × ℂ) (1, 0))
    (L : Path ((0, 0) : ℝ × ℂ) (2 * π * k, 0)) (hL : ∀ t, torusUnroll (L t) = p t) :
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk (coreLoop k) := by
  let S : Path ((0, 0) : ℝ × ℂ) (2 * π * k, 0) :=
    { toFun := fun t => (2 * π * k * t, 0)
      source' := by simp
      target' := by simp }
  have h : L.Homotopic S := SimplyConnectedSpace.paths_homotopic L S
  obtain ⟨F⟩ := h.map torusUnroll
  refine Path.Homotopic.Quotient.eq.2 ⟨?_⟩
  exact
    { toFun := fun x => F x
      continuous_toFun := F.continuous
      map_zero_left := fun t => (F.apply_zero t).trans (hL t)
      map_one_left := fun t => (F.apply_one t).trans rfl
      prop' := fun s t ht => (F.prop' s t ht).trans (hL t) }

/-- The class of the core loop. -/
def coreClass (k : ℤ) : FundamentalGroup (Circle × ℂ) (1, 0) :=
  FundamentalGroup.fromPath (.mk (coreLoop k))

lemma coreClass_add (j k : ℤ) : coreClass (j + k) = coreClass k * coreClass j := by
  let A : Path ((0, 0) : ℝ × ℂ) (2 * π * j, 0) :=
    { toFun := fun t => (2 * π * j * t, 0)
      source' := by simp
      target' := by simp }
  let B : Path ((2 * π * j, 0) : ℝ × ℂ) (2 * π * ((j + k : ℤ) : ℝ), 0) :=
    { toFun := fun t => (2 * π * j + 2 * π * k * t, 0)
      source' := by simp
      target' := by simp [mul_add] }
  have h := mk_eq_coreLoop ((coreLoop j).trans (coreLoop k)) (A.trans B) fun t => by
    simp only [Path.trans_apply]
    split
    · rfl
    · refine Prod.ext ?_ rfl
      show Circle.exp (2 * π * j + _) = Circle.exp _
      rw [Circle.exp_add, mul_comm (2 * π) (j : ℝ), Circle.exp_int_mul_two_pi, one_mul]
  exact (congrArg FundamentalGroup.fromPath h).symm.trans rfl

/-- Every loop in `S¹ × ℂ` is a power of the core. -/
theorem exists_coreClass (γ : FundamentalGroup (Circle × ℂ) (1, 0)) : ∃ k, γ = coreClass k := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  let c : C(I, Circle) := ⟨fun t => (p t).1, by fun_prop⟩
  have hc : c 0 = Circle.exp 0 := by simp [c]
  obtain ⟨l, hl, hl0⟩ := (⟨Circle.isCoveringMap_exp.liftPath c 0 hc,
    Circle.isCoveringMap_exp.liftPath_lifts c 0 hc, Circle.isCoveringMap_exp.liftPath_zero c 0 hc⟩ :
    ∃ l : C(I, ℝ), Circle.exp ∘ l = c ∧ l 0 = 0)
  have hl1 : Circle.exp (l 1) = 1 := by
    have := congrFun hl 1
    simpa [c] using this
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 hl1
  let L : Path ((0, 0) : ℝ × ℂ) (2 * π * k, 0) :=
    { toFun := fun t => (l t, (p t).2)
      source' := by simp [hl0]
      target' := by simp [hk, mul_comm] }
  refine ⟨k, ?_⟩
  have h := mk_eq_coreLoop p L fun t => Prod.ext (congrFun hl t) rfl
  exact (show γ = FundamentalGroup.fromPath (FundamentalGroup.toPath γ) from rfl).trans
    (congrArg FundamentalGroup.fromPath (hp.symm.trans h))

theorem mem_zpowers_coreClass (γ : FundamentalGroup (Circle × ℂ) (1, 0)) :
    γ ∈ Subgroup.zpowers (coreClass 1) := by
  have h0 : coreClass 0 = 1 := by
    have h := coreClass_add 0 0
    rw [add_zero] at h
    exact right_eq_mul.1 h
  have key : ∀ k : ℤ, coreClass k ∈ Subgroup.zpowers (coreClass 1) := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [h0]; exact one_mem _
    | succ n ih => rw [coreClass_add]; exact mul_mem (Subgroup.mem_zpowers _) ih
    | pred n ih =>
      have := coreClass_add (-(n : ℤ) - 1) 1
      rw [sub_add_cancel] at this
      rw [eq_inv_mul_of_mul_eq this.symm]
      exact mul_mem (inv_mem (Subgroup.mem_zpowers _)) ih
  obtain ⟨k, rfl⟩ := exists_coreClass γ
  exact key k

lemma Knot.sphereImage_unknot : Knot.unknot.1.sphereImage = standardCircle := by
  ext q
  simp only [Knot.unknot, Link.sphereImage, Link.image, Link.unlink, Set.mem_image, Set.mem_iUnion,
    Set.mem_range, standardCircle, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨i, t, rfl⟩, rfl⟩
    simp [toSphereThree, SphereThree.mk', sqLength, Link.unitCircleAt, add_comm]
  · rintro ⟨h2, h3⟩
    have hs := SphereThree.sq_sum_eq_one q
    have hq : q ≠ SphereThree.northPole := fun h => by
      simp [h, SphereThree.northPole, SphereThree.mk'] at h3
    refine ⟨ofSphereThree q, ⟨0, ?_⟩, toSphereThree_ofSphereThree hq⟩
    set z : ℂ := ⟨q.1 0, q.1 1⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      rw [h2, h3] at hs; linarith
    refine ⟨z.arg / (2 * Real.pi), ?_⟩
    have hp : (2 * Real.pi) * (z.arg / (2 * Real.pi)) = z.arg := by
      field_simp [Real.pi_ne_zero]
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    ext j
    fin_cases j <;>
      simp [Link.unitCircleAt, ofSphereThree, h2, h3, hp, Complex.cos_arg hz0, Complex.sin_arg,
        hz, z]

/-- The complement of the standard unknot is path connected. -/
instance : PathConnectedSpace ↥(Knot.unknot.1.sphereImage)ᶜ :=
  let e := standardCircleComplHomeomorph.trans
    (Homeomorph.setCongr (congrArg Compl.compl Knot.sphereImage_unknot.symm))
  e.surjective.pathConnectedSpace e.continuous

end Port

end
