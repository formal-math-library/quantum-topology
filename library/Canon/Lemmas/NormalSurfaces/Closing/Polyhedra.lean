/-
Polyhedra in the tetrahedron cut out by affine forms, and their sections.
-/
import Canon.Lemmas.NormalSurface.PieceCuts
import Canon.Lemmas.Topology.ConvexCuts
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Polyhedra in the tetrahedron

Finitely many affine forms, each given by its values at the vertices, cut a body out of the plane
of the points of coordinate sum one.  If the body lies in the tetrahedron and some point is
strictly inside, it is a ball whose sphere is where some form vanishes.  A section by one more
form that takes both signs inside is a disc with the same rim, also when only the section is
required to lie in the tetrahedron.

## Main results

* `NormalSurfaces.isBallPair_formBody`: the ball.
* `NormalSurfaces.isBallPair_formSection`: the disc.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric NormalSurface

namespace NormalSurfaces

variable {ι : Type*} (c : ι → Fin 4 → ℝ)

/-- The points at which all forms are nonnegative. -/
def formBody : Set (stdSimplex ℝ (Fin 4)) :=
  {x | ∀ i, 0 ≤ affineValue (c i) x}

/-- The points at which some form vanishes. -/
def formWalls : Set (stdSimplex ℝ (Fin 4)) :=
  {x | ∃ i, affineValue (c i) x = 0}

/-- The point of coordinate sum one over three free coordinates. -/
def sumOneLift (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.snoc u (1 - ∑ i, u i)

/-- It has coordinate sum one. -/
theorem sum_sumOneLift (u : Fin 3 → ℝ) : ∑ a, sumOneLift u a = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [sumOneLift, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- A point of coordinate sum one is the lift of its free coordinates. -/
theorem sumOneLift_init {y : Fin 4 → ℝ} (hy : ∑ a, y a = 1) :
    sumOneLift (fun i => y i.castSucc) = y := by
  rw [Fin.sum_univ_castSucc] at hy
  funext a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simp only [sumOneLift, Fin.snoc_last]
    linarith
  · simp [sumOneLift]

/-- A form on the free coordinates. -/
noncomputable def sumOneForm (f : Fin 4 → ℝ) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ where
  toFun u := ∑ a, f a * sumOneLift u a
  linear := ∑ i : Fin 3, (f i.castSucc - f (Fin.last 3)) • LinearMap.proj i
  map_vadd' u v := by
    simp only [vadd_eq_add, sumOneLift, Fin.sum_univ_castSucc (n := 3), Fin.snoc_castSucc,
      Fin.snoc_last, Pi.add_apply, Finset.sum_add_distrib, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, mul_add, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring

/-- Its value. -/
theorem sumOneForm_apply (f : Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    sumOneForm f u = ∑ a, f a * sumOneLift u a :=
  rfl

/-- On the tetrahedron it is the affine form. -/
theorem sumOneForm_init (f : Fin 4 → ℝ) (x : stdSimplex ℝ (Fin 4)) :
    sumOneForm f (fun i => (x : Fin 4 → ℝ) i.castSucc) = affineValue f x := by
  exact congrArg (fun y : Fin 4 → ℝ => ∑ a, f a * y a) (sumOneLift_init x.2.2)

/-- The body in the free coordinates. -/
def sumOneBody : Set (Fin 3 → ℝ) :=
  {u | ∀ i, 0 ≤ sumOneForm (c i) u}

/-- It is convex. -/
theorem convex_sumOneBody : Convex ℝ (sumOneBody c) := fun u hu v hv a b ha hb hab i => by
  rw [Convex.combo_affine_apply hab]
  exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))

/-- It is compact when bounded below in every coordinate. -/
theorem isCompact_sumOneBody {R : ℝ}
    (hR : ∀ y : Fin 4 → ℝ, ∑ a, y a = 1 → (∀ i, 0 ≤ ∑ a, c i a * y a) → ∀ a, -R ≤ y a) :
    IsCompact (sumOneBody c) := by
  refine (isCompact_univ_pi fun _ : Fin 3 =>
    isCompact_Icc (a := -R) (b := 1 + 3 * R)).of_isClosed_subset ?_ fun u hu i _ => ?_
  · simp only [sumOneBody, ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (sumOneForm (c i)).continuous_of_finiteDimensional
  · have h := hR (sumOneLift u) (sum_sumOneLift u) hu
    have hsum := sum_sumOneLift u
    rw [Fin.sum_univ_four] at hsum
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have hi : u i = sumOneLift u i.castSucc := by simp [sumOneLift]
    rw [mem_Icc, hi]
    fin_cases i <;> constructor <;> simp only [Fin.reduceFinMk, Fin.reduceCastSucc] <;> linarith

/-- With a point strictly inside, the interior is cut out by the strict inequalities. -/
theorem interior_sumOneBody [Finite ι] {p : Fin 3 → ℝ} (hp : ∀ i, 0 < sumOneForm (c i) p) :
    interior (sumOneBody c) = {u | ∀ i, 0 < sumOneForm (c i) u} := by
  refine Subset.antisymm (fun u hu i => ?_) (interior_maximal (fun u hu i => (hu i).le) ?_)
  · have hev : ∀ᶠ s : ℝ in nhdsWithin 0 (Ioi 0), u + s • (u - p) ∈ sumOneBody c :=
      nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop :
        Continuous fun s : ℝ => u + s • (u - p))).preimage_mem_nhds
          (by simpa using mem_interior_iff_mem_nhds.1 hu))
    obtain ⟨s, hs, hs0 : 0 < s⟩ := (hev.and self_mem_nhdsWithin).exists
    have h := hs i
    have e : u + s • (u - p) = (1 + s) • u + (-s) • p := by module
    rw [e, Convex.combo_affine_apply (by ring)] at h
    simp only [smul_eq_mul] at h
    nlinarith [hp i]
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (sumOneForm (c i)).continuous_of_finiteDimensional

/-- On the body the frontier is where some form vanishes. -/
theorem mem_frontier_sumOneBody_iff [Finite ι] {R : ℝ}
    (hR : ∀ y : Fin 4 → ℝ, ∑ a, y a = 1 → (∀ i, 0 ≤ ∑ a, c i a * y a) → ∀ a, -R ≤ y a)
    {p : Fin 3 → ℝ} (hp : ∀ i, 0 < sumOneForm (c i) p) {u : Fin 3 → ℝ} (hu : u ∈ sumOneBody c) :
    u ∈ frontier (sumOneBody c) ↔ ∃ i, sumOneForm (c i) u = 0 := by
  rw [(isCompact_sumOneBody c hR).isClosed.frontier_eq, interior_sumOneBody c hp]
  simp only [mem_sdiff, hu, true_and, mem_ofPred_eq, not_forall, not_lt]
  exact exists_congr fun i => ⟨fun h => h.antisymm (hu i), fun h => h.le⟩

/-- The free coordinates of the points of the tetrahedron over a set. -/
noncomputable def sumOneHomeomorph (P : Set (Fin 3 → ℝ))
    (hP : ∀ u ∈ P, ∀ a, 0 ≤ sumOneLift u a) :
    {x : stdSimplex ℝ (Fin 4) | (fun i : Fin 3 => (x : Fin 4 → ℝ) i.castSucc) ∈ P} ≃ₜ P where
  toFun x := ⟨fun i => (x.1 : Fin 4 → ℝ) i.castSucc, x.2⟩
  invFun u := ⟨⟨sumOneLift u.1, hP u.1 u.2, sum_sumOneLift u.1⟩, by
    show (fun i : Fin 3 => sumOneLift u.1 i.castSucc) ∈ P
    simp [sumOneLift]⟩
  left_inv x := Subtype.ext (Subtype.ext (sumOneLift_init x.1.2.2))
  right_inv u := Subtype.ext (funext fun i => by
    show sumOneLift u.1 i.castSucc = _
    simp [sumOneLift])
  continuous_toFun := by
    exact Continuous.subtype_mk (continuous_pi fun i => (continuous_apply i.castSucc).comp
      (continuous_subtype_val.comp continuous_subtype_val)) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact Continuous.finSnoc (by fun_prop) (by fun_prop)

/-- **A body of forms in the tetrahedron is a ball.** -/
theorem isBallPair_formBody [Finite ι]
    (hnn : ∀ y : Fin 4 → ℝ, ∑ a, y a = 1 → (∀ i, 0 ≤ ∑ a, c i a * y a) → ∀ a, 0 ≤ y a)
    (hpos : ∃ y : Fin 4 → ℝ, ∑ a, y a = 1 ∧ ∀ i, 0 < ∑ a, c i a * y a) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (formBody c) (formWalls c) := by
  have hR : ∀ y : Fin 4 → ℝ, ∑ a, y a = 1 → (∀ i, 0 ≤ ∑ a, c i a * y a) → ∀ a, -(0 : ℝ) ≤ y a :=
    fun y h h' a => neg_zero.trans_le (hnn y h h' a)
  obtain ⟨y, hy, hpos⟩ := hpos
  set p : Fin 3 → ℝ := fun i => y i.castSucc
  have hp : ∀ i, 0 < sumOneForm (c i) p := fun i => by
    rw [sumOneForm_apply, sumOneLift_init hy]
    exact hpos i
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq
    (show Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp)
    (convex_sumOneBody c) (isCompact_sumOneBody c hR)
    ⟨p, (interior_sumOneBody c hp).symm ▸ hp⟩
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (isCompact_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  let j : formBody c ≃ₜ sumOneBody c := (Homeomorph.setCongr (by
    ext x
    simp only [formBody, sumOneBody, mem_ofPred_eq, sumOneForm_init])).trans
      (sumOneHomeomorph (sumOneBody c) fun u hu => hnn _ (sum_sumOneLift u) hu)
  refine ⟨j.trans e, fun x => ?_⟩
  rw [Homeomorph.trans_apply, ← mem_sphere_zero_iff_norm,
    ← frontier_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, ← he,
    mem_frontier_sumOneBody_iff c hR hp (j x).2]
  refine exists_congr fun i => ?_
  show affineValue (c i) x.1 = 0 ↔ sumOneForm (c i) (fun k => (x.1 : Fin 4 → ℝ) k.castSucc) = 0
  rw [sumOneForm_init]

/-- **A section of a body of forms is a disc.** -/
theorem isBallPair_formSection [Finite ι] (f : Fin 4 → ℝ) {R : ℝ}
    (hR : ∀ y : Fin 4 → ℝ, ∑ a, y a = 1 → (∀ i, 0 ≤ ∑ a, c i a * y a) → ∀ a, -R ≤ y a)
    (hnn : ∀ y : Fin 4 → ℝ, ∑ a, y a = 1 → (∀ i, 0 ≤ ∑ a, c i a * y a) →
      ∑ a, f a * y a = 0 → ∀ a, 0 ≤ y a)
    (hn : ∃ y : Fin 4 → ℝ, ∑ a, y a = 1 ∧ (∀ i, 0 < ∑ a, c i a * y a) ∧ ∑ a, f a * y a < 0)
    (hp : ∃ y : Fin 4 → ℝ, ∑ a, y a = 1 ∧ (∀ i, 0 ≤ ∑ a, c i a * y a) ∧ 0 < ∑ a, f a * y a) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) (formBody c ∩ {x | affineValue f x = 0})
      (formWalls c) := by
  obtain ⟨y, hy, hys, hyn⟩ := hn
  obtain ⟨z, hz, hzs, hzp⟩ := hp
  set p : Fin 3 → ℝ := fun i => y i.castSucc
  have hps : ∀ i, 0 < sumOneForm (c i) p := fun i => by
    rw [sumOneForm_apply, sumOneLift_init hy]
    exact hys i
  have hK := isCompact_sumOneBody c hR
  obtain ⟨a, ha⟩ := BallCut.isBallPair_section (F := EuclideanSpace ℝ (Fin 2))
    (f := sumOneForm f) (by simp) (convex_sumOneBody c) hK
    ⟨p, (interior_sumOneBody c hps).symm ▸ hps⟩
    ⟨p, fun i => (hps i).le, by rw [sumOneForm_apply, sumOneLift_init hy]; exact hyn⟩
    ⟨fun i => z i.castSucc, fun i => by rw [sumOneForm_apply, sumOneLift_init hz]; exact hzs i,
      by rw [sumOneForm_apply, sumOneLift_init hz]; exact hzp⟩
  let j : (formBody c ∩ {x | affineValue f x = 0} : Set (stdSimplex ℝ (Fin 4))) ≃ₜ
      {x : sumOneBody c | sumOneForm f x = 0} :=
    ((Homeomorph.setCongr (by
      ext x
      simp only [formBody, sumOneBody, mem_inter_iff, mem_ofPred_eq, sumOneForm_init])).trans
        (sumOneHomeomorph (sumOneBody c ∩ {u | sumOneForm f u = 0})
          fun u hu => hnn _ (sum_sumOneLift u) hu.1 hu.2)).trans
      { toFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
        invFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine ⟨j.trans a, fun x => ?_⟩
  rw [Homeomorph.trans_apply, ← ha, mem_preimage, mem_frontier_sumOneBody_iff c hR hps (j x).1.2]
  refine exists_congr fun i => ?_
  show affineValue (c i) x.1 = 0 ↔ sumOneForm (c i) (fun k => (x.1 : Fin 4 → ℝ) k.castSucc) = 0
  rw [sumOneForm_init]

end NormalSurfaces
