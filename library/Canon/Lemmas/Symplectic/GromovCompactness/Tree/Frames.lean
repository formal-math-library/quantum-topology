/-
The Möbius parameters of the vertices of a bubble tree.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleTree
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.DiscAutomorphism
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Parent
import Mathlib.Analysis.Complex.Basic

/-!
# Parameters of a bubble tree

A vertex of a bubble tree is seen at a centre and a scale.  As a Möbius transformation this is an
affine map, preceded by the Cayley map when the vertex lives on the half plane, so that its
component is parametrised by the closed disc.  Along each edge the changes of parameters collapse
to the two points of the node.

## Main definitions

* `Symplectic.GromovCompactness.planePoint`, `planeFrame`, `sideChart`: points, affine maps and
  the chart of a side as data on the sphere.
* `BubbleTree.param`, `BubbleTree.upNode`, `BubbleTree.downNode`: parameters and nodes.

## Main results

* `BubbleTree.collapsesTo_param`: collapse along the edges.
* `BubbleTree.side_parent_eq_halfPlane`: the half planes form a subtree at the root.
* `BubbleTree.ncard_children`, `BubbleTree.mass_eq_sum_below`: children and masses.
-/

open Filter Topology Set Metric Matrix JHolomorphic
open scoped Manifold

noncomputable section

namespace Symplectic.GromovCompactness

/-- A point of `ℝ × ℝ` as a point of the sphere. -/
def planePoint (z : ℝ × ℝ) : OnePoint ℂ := ((Complex.equivRealProdCLM.symm z : ℂ) : OnePoint ℂ)

open Classical in
/-- The affine map of `affineMap c r` as a Möbius transformation; the identity for `r = 0`. -/
def planeFrame (c : ℝ × ℝ) (r : ℝ) : GL (Fin 2) ℂ :=
  if hr : (r : ℂ) = 0 then 1 else affineGL (Complex.equivRealProdCLM.symm c) (r : ℂ) hr

/-- For a non-zero scale the frame is the affine map. -/
theorem planeFrame_eq {c : ℝ × ℝ} {r : ℝ} (hr : r ≠ 0) :
    planeFrame c r = affineGL (Complex.equivRealProdCLM.symm c) (r : ℂ)
      (Complex.ofReal_ne_zero.2 hr) := by
  classical
  exact dif_neg (Complex.ofReal_ne_zero.2 hr)

/-- The affine map of the plane in the coordinate of `ℂ`. -/
theorem equivRealProd_symm_affineMap (c z : ℝ × ℝ) (r : ℝ) :
    Complex.equivRealProdCLM.symm (affineMap c r z) =
      Complex.equivRealProdCLM.symm c + (r : ℂ) * Complex.equivRealProdCLM.symm z := by
  rw [affineMap_apply, map_add, map_smul, Complex.real_smul]

/-- The frame moves points as the affine map does. -/
theorem planeFrame_smul_planePoint {c : ℝ × ℝ} {r : ℝ} (hr : r ≠ 0) (z : ℝ × ℝ) :
    planeFrame c r • planePoint z = planePoint (affineMap c r z) := by
  rw [planeFrame_eq hr, planePoint, planePoint, affineGL_smul_coe, equivRealProd_symm_affineMap]

/-- Two frames make one. -/
theorem planeFrame_mul {c c' : ℝ × ℝ} {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) :
    planeFrame c r * planeFrame c' r' = planeFrame (affineMap c r c') (r * r') := by
  rw [planeFrame_eq hr, planeFrame_eq hr', planeFrame_eq (mul_ne_zero hr hr')]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [affineGL, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two,
      add_comm, mul_comm]

/-- The half plane is not the plane. -/
theorem halfPlane_ne_univ : halfPlane ≠ (univ : Set (ℝ × ℝ)) := fun h =>
  absurd ((h ▸ mem_univ ((-1 : ℝ), (0 : ℝ))) : ((-1 : ℝ), (0 : ℝ)) ∈ halfPlane)
    (by simp [halfPlane])

open Classical in
/-- The chart of a side: the Cayley map for the half plane, the identity for the plane. -/
def sideChart (S : Set (ℝ × ℝ)) : GL (Fin 2) ℂ := if S = halfPlane then cayleyGL else 1

/-- The chart of the half plane. -/
@[simp] theorem sideChart_halfPlane : sideChart halfPlane = cayleyGL := by
  classical exact if_pos rfl

/-- The chart of the plane. -/
@[simp] theorem sideChart_univ : sideChart univ = 1 := by
  classical exact if_neg halfPlane_ne_univ.symm

/-- A chart is its own inverse on the sphere. -/
theorem sideChart_inv_smul (S : Set (ℝ × ℝ)) (x : OnePoint ℂ) :
    (sideChart S)⁻¹ • x = sideChart S • x := by
  by_cases h : S = halfPlane
  · rw [h, sideChart_halfPlane, cayleyGL_inv_smul]
  · classical rw [sideChart, if_neg h, inv_one]

/-- The Cayley image of a point of the half plane is on the circle exactly on the edge. -/
theorem exists_norm_cayley_planePoint {z : ℝ × ℝ} (hz : 0 ≤ z.1) :
    ∃ w : ℂ, cayleyGL • planePoint z = w ∧ (z.1 = 0 → ‖w‖ = 1) ∧ (0 < z.1 → ‖w‖ < 1) := by
  set a := Complex.equivRealProdCLM.symm z
  have hre : a.re = z.1 := by simp [a, Complex.equivRealProdCLM_symm_apply]
  have hne : a + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hre] at this
    linarith
  have hpos : 0 < ‖a + 1‖ := norm_pos_iff.2 hne
  have hsq : ‖a + 1‖ ^ 2 = ‖1 - a‖ ^ 2 + 4 * z.1 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, ← hre]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re,
      Complex.add_im]
    ring
  refine ⟨(1 - a) / (a + 1), ?_, fun h => ?_, fun h => ?_⟩
  · rw [planePoint, cayleyGL_smul_coe, if_neg hne]
  · rw [norm_div, div_eq_one_iff_eq hpos.ne']
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by rw [hsq, h]; ring)
  · rw [norm_div, div_lt_one hpos]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {ħ : ℝ} {S : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} {m : ℝ}

namespace BubbleTree

variable (T : BubbleTree L e Ω J₀ ħ S v w m)

/-- The parent, the root being its own. -/
def parentFn (i : T.vertex) : T.vertex := (T.parent i).getD T.root

/-- A vertex other than the root has a parent. -/
theorem parent_eq_some {i : T.vertex} (hi : i ≠ T.root) : T.parent i = some (T.parentFn i) := by
  rcases h : T.parent i with _ | j
  · exact absurd ((T.parent_eq_none i).1 h) hi
  · simp [parentFn, h]

/-- The parents make a rooted tree. -/
theorem isRootedBy : IsRootedBy T.parentFn T.root T.depth := fun i hi =>
  T.depth_lt i _ (T.parent_eq_some hi)

/-- The parent of a child. -/
theorem parent_eq_some_iff {i j : T.vertex} :
    T.parent i = some j ↔ i ≠ T.root ∧ T.parentFn i = j := by
  refine ⟨fun h => ⟨fun he => ?_, by simp [parentFn, h]⟩, fun h => h.2 ▸ T.parent_eq_some h.1⟩
  rw [(T.parent_eq_none i).2 he] at h
  exact Option.some_ne_none j h.symm

/-- Induction from the root to the leaves. -/
theorem induction {P : T.vertex → Prop} (hroot : P T.root)
    (hstep : ∀ i j, T.parent i = some j → P j → P i) (i : T.vertex) : P i := by
  induction hk : T.depth i using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rcases h : T.parent i with _ | j
    · exact (T.parent_eq_none i).1 h ▸ hroot
    · exact hstep i j h (ih _ (hk ▸ T.depth_lt i j h) j rfl)

/-- The relative scales are positive and the relative centres admissible. -/
theorem rel_pos_and_mem (i : T.vertex) (k : ℕ) :
    0 < T.relScale i k ∧ T.relCentre i k ∈ scalingCentres (T.side i) := by
  rcases h : T.parent i with _ | j
  · obtain rfl := (T.parent_eq_none i).1 h
    exact ⟨T.node_root.scale_pos k, T.node_root.centre_mem k⟩
  · exact ⟨(T.node i j h).scale_pos k, (T.node i j h).centre_mem k⟩

/-- The relative centres and scales tend to zero. -/
theorem tendsto_rel (i : T.vertex) :
    Tendsto (T.relCentre i) atTop (𝓝 0) ∧ Tendsto (T.relScale i) atTop (𝓝 0) := by
  rcases h : T.parent i with _ | j
  · obtain rfl := (T.parent_eq_none i).1 h
    exact ⟨T.node_root.tendsto_centre, T.node_root.tendsto_scale⟩
  · exact ⟨(T.node i j h).tendsto_centre, (T.node i j h).tendsto_scale⟩

/-- The absolute scales are positive. -/
theorem scale_pos (i : T.vertex) (k : ℕ) : 0 < T.scale i k := by
  refine T.induction (P := fun i => 0 < T.scale i k) ?_ (fun i j h hj => ?_) i
  · rw [T.scale_root]
    exact (T.rel_pos_and_mem _ k).1
  · rw [T.scale_eq i j h k]
    exact mul_pos hj (T.rel_pos_and_mem i k).1

/-- The bubble at a vertex, whatever its parent. -/
theorem node_data (i : T.vertex) :
    (T.points i : Set (ℝ × ℝ)) ⊆ T.side i ∧
      T.mass i = (energyOn Ω e (T.side i) (T.limit i) univ).toReal +
        ∑ z ∈ T.points i, T.pointMass i z := by
  rcases h : T.parent i with _ | j
  · obtain rfl := (T.parent_eq_none i).1 h
    refine ⟨T.node_root.subset, ?_⟩
    rw [T.mass_root]
    exact T.node_root.mass_eq
  · exact ⟨(T.node i j h).subset, (T.node i j h).mass_eq⟩

/-- **The half planes form a subtree at the root.** -/
theorem side_parent_eq_halfPlane {i j : T.vertex} (h : T.parent i = some j)
    (hi : T.side i = halfPlane) : T.side j = halfPlane ∧ (T.attach i).1 = 0 := by
  have hadm : T.attach i ∈ scalingCentres (T.side j) := by
    by_contra hn
    exact halfPlane_ne_univ (hi.symm.trans (T.side_of_notMem i j h hn))
  have hj : T.side j = halfPlane := (T.side_of_mem i j h hadm).symm.trans hi
  rw [hj, scalingCentres_halfPlane] at hadm
  exact ⟨hj, hadm⟩

/-- A plane under a half plane sits at an interior point. -/
theorem attach_pos {i j : T.vertex} (h : T.parent i = some j) (hi : T.side i = univ)
    (hj : T.side j = halfPlane) : 0 < (T.attach i).1 := by
  have hS := (T.node_data j).1 (T.attach_mem i j h)
  rw [hj] at hS
  refine lt_of_le_of_ne hS.1 fun he => ?_
  have hadm : T.attach i ∈ scalingCentres (T.side j) := by
    rw [hj, scalingCentres_halfPlane]
    exact he.symm
  exact halfPlane_ne_univ (hj ▸ (T.side_of_mem i j h hadm).symm.trans hi)

/-- The parameter of a vertex: its centre and scale after the chart of its side. -/
def param (i : T.vertex) (k : ℕ) : GL (Fin 2) ℂ :=
  planeFrame (T.centre i k) (T.scale i k) * sideChart (T.side i)

/-- The point towards the parent. -/
def upNode (i : T.vertex) : OnePoint ℂ := sideChart (T.side i) • OnePoint.infty

/-- The point of the parent. -/
def downNode (i : T.vertex) : OnePoint ℂ :=
  sideChart (T.side (T.parentFn i)) • planePoint (T.attach i)

/-- The change of parameters along an edge. -/
theorem inv_param_mul_param {i j : T.vertex} (h : T.parent i = some j) (k : ℕ) :
    (T.param j k)⁻¹ * T.param i k =
      (sideChart (T.side j))⁻¹ * planeFrame (affineMap (T.attach i) 1 (T.relCentre i k))
        (T.relScale i k) * sideChart (T.side i) := by
  have hj := (T.scale_pos j k).ne'
  have hr := ((T.rel_pos_and_mem i k).1).ne'
  have key : planeFrame (T.centre i k) (T.scale i k) =
      planeFrame (T.centre j k) (T.scale j k) *
        planeFrame (affineMap (T.attach i) 1 (T.relCentre i k)) (T.relScale i k) := by
    rw [planeFrame_mul hj hr, T.centre_eq i j h k, T.scale_eq i j h k]
    congr 1
    simp [affineMap, smul_add, add_assoc]
  simp only [param, key, _root_.mul_inv_rev]
  group

/-- **Collapse along an edge**: the change to the child's parameter tends to the point of the
parent off the child's point towards it. -/
theorem collapsesTo_param {i : T.vertex} (hi : i ≠ T.root) :
    CollapsesTo (fun k => (T.param (T.parentFn i) k)⁻¹ * T.param i k) atTop (T.upNode i)
      (T.downNode i) := by
  have h := T.parent_eq_some hi
  have hr : ∀ k, (T.relScale i k : ℂ) ≠ 0 := fun k =>
    Complex.ofReal_ne_zero.2 (T.rel_pos_and_mem i k).1.ne'
  have hc : Tendsto (fun k => Complex.equivRealProdCLM.symm
      (affineMap (T.attach i) 1 (T.relCentre i k))) atTop
      (𝓝 (Complex.equivRealProdCLM.symm (T.attach i))) := by
    refine (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp ?_
    simpa [affineMap] using (T.tendsto_rel i).1.const_add (T.attach i)
  have hbase := (collapsesTo_sphereChild hr hc (T.tendsto_rel i).2).conj
    ((sideChart (T.side (T.parentFn i)))⁻¹) (sideChart (T.side i))
  rw [sideChart_inv_smul, sideChart_inv_smul] at hbase
  refine hbase.congr (Eventually.of_forall fun k => ?_)
  simp only [T.inv_param_mul_param h k, planeFrame_eq (T.rel_pos_and_mem i k).1.ne']

/-- A half-plane vertex meets its parent at `-1`. -/
theorem upNode_halfPlane {i : T.vertex} (hi : T.side i = halfPlane) :
    T.upNode i = ((-1 : ℂ) : OnePoint ℂ) := by
  rw [upNode, hi, sideChart_halfPlane, cayleyGL_smul_infty]

/-- A half-plane vertex meets a half-plane child on the circle. -/
theorem downNode_halfPlane {i : T.vertex} (hi : i ≠ T.root) (hs : T.side i = halfPlane) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ T.downNode i = z := by
  obtain ⟨hj, he⟩ := T.side_parent_eq_halfPlane (T.parent_eq_some hi) hs
  obtain ⟨z, hz, hcircle, -⟩ := exists_norm_cayley_planePoint he.ge
  exact ⟨z, hcircle he, by rw [downNode, hj, sideChart_halfPlane, hz]⟩

/-- A half-plane vertex meets a plane child inside the disc. -/
theorem downNode_univ {i : T.vertex} (hi : i ≠ T.root) (hs : T.side i = univ)
    (hj : T.side (T.parentFn i) = halfPlane) : ∃ z : ℂ, ‖z‖ < 1 ∧ T.downNode i = z := by
  have hpos := T.attach_pos (T.parent_eq_some hi) hs hj
  obtain ⟨z, hz, -, hin⟩ := exists_norm_cayley_planePoint hpos.le
  exact ⟨z, hin hpos, by rw [downNode, hj, sideChart_halfPlane, hz]⟩

/-- Children of one vertex sit at different points. -/
theorem downNode_inj {i i' : T.vertex} (hi : i ≠ T.root) (hi' : i' ≠ T.root)
    (hp : T.parentFn i = T.parentFn i') (hd : T.downNode i = T.downNode i') : i = i' := by
  rw [downNode, downNode, hp, smul_left_cancel_iff, planePoint, planePoint, OnePoint.coe_eq_coe,
    EmbeddingLike.apply_eq_iff_eq] at hd
  exact (T.existsUnique_child _ _ (T.attach_mem i _ (T.parent_eq_some hi))).unique
    ⟨T.parent_eq_some hi, rfl⟩ ⟨(T.parent_eq_some hi').trans (congrArg some hp.symm), hd.symm⟩

/-- No child sits at the point towards the parent. -/
theorem downNode_ne_upNode (i : T.vertex) : T.downNode i ≠ T.upNode (T.parentFn i) := by
  rw [downNode, upNode, Ne, smul_left_cancel_iff]
  exact OnePoint.coe_ne_infty _

/-- The children correspond to the points. -/
theorem ncard_children (j : T.vertex) :
    {i | i ≠ T.root ∧ T.parentFn i = j}.ncard = (T.points j).card := by
  classical
  rw [← Set.ncard_coe_finset]
  refine ncard_congr (fun i _ => T.attach i)
    (fun i hi => T.attach_mem i j (T.parent_eq_some_iff.2 hi)) (fun a b ha hb he => ?_) fun z hz => ?_
  · exact (T.existsUnique_child j _ (T.attach_mem a j (T.parent_eq_some_iff.2 ha))).unique
      ⟨T.parent_eq_some_iff.2 ha, rfl⟩ ⟨T.parent_eq_some_iff.2 hb, he.symm⟩
  · obtain ⟨i, ⟨h1, h2⟩, -⟩ := T.existsUnique_child j z hz
    exact ⟨i, T.parent_eq_some_iff.1 h1, h2⟩

open Classical in
/-- **The mass of a vertex is the energy of its branch.** -/
theorem mass_eq_sum_below (i : T.vertex) :
    T.mass i = letI := T.fintype; ∑ x with IsBelow T.parentFn T.root i x,
      (energyOn Ω e (T.side x) (T.limit x) univ).toReal := by
  let := T.fintype
  refine T.isRootedBy.eq_sum_below (fun x => (energyOn Ω e (T.side x) (T.limit x) univ).toReal)
    T.mass (fun j => ?_) i
  rw [(T.node_data j).2]
  congr 1
  refine Finset.sum_bij' (fun z hz => (T.existsUnique_child j z hz).exists.choose)
    (fun c _ => T.attach c) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      T.parent_eq_some_iff.1 (T.existsUnique_child j z hz).exists.choose_spec.1⟩
  · intro c hc
    exact T.attach_mem c j (T.parent_eq_some_iff.2 (Finset.mem_filter.1 hc).2)
  · intro z hz
    exact (T.existsUnique_child j z hz).exists.choose_spec.2
  · intro c hc
    have hcj := T.parent_eq_some_iff.2 (Finset.mem_filter.1 hc).2
    have hz := T.attach_mem c j hcj
    exact (T.existsUnique_child j _ hz).unique
      (T.existsUnique_child j _ hz).exists.choose_spec ⟨hcj, rfl⟩
  · intro z hz
    obtain ⟨h1, h2⟩ := (T.existsUnique_child j z hz).exists.choose_spec
    conv_lhs => rw [← h2]
    exact T.pointMass_attach _ j h1

end BubbleTree

end Symplectic.GromovCompactness
