/-
Positively oriented arcs in a closed oriented one-manifold.
-/
import Canon.Lemmas.OpenClosedTFT.Boundary.CircleArcs
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Positively oriented arcs in a closed oriented one-manifold

A closed oriented one-manifold is the product of its finite set of components with the circle,
through the chosen parametrisations.  An injective continuous arc in it that preserves
orientation at one interior time is, read in these coordinates, the image of an interval of the
line run in the positive direction.  So pairwise disjoint arcs of this kind give circle arcs, and
the complement of the open arcs is an arc system.

## Main definitions and results

* `OpenClosedTFT.circlesHomeomorph`: the coordinates.
* `OpenClosedTFT.IsPositiveArc`: the arcs.
* `OpenClosedTFT.IsPositiveArc.exists_lift`: their increasing lifts.
* `OpenClosedTFT.ArcFamily`: disjoint positive arcs; `ArcFamily.circleArcs`,
  `ArcFamily.freeHomeomorph`, `ArcFamily.boundaryArcs`: the free arc system.
-/

open Function Set Real Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace OpenClosedTFT

open BordismB

open Manifold (lineOrientation)

variable (N : ClosedOrientedManifold 1)

instance instFiniteComponents : Finite (ConnectedComponents N.carrier) :=
  have : LocallyConnectedSpace N.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) N.carrier
  inferInstance

/-- A closed oriented one-manifold is the product of its components with the circle, through the
chosen parametrisations. -/
def circlesHomeomorph : ConnectedComponents N.carrier × Circle ≃ₜ N.carrier :=
  have : LocallyConnectedSpace N.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) N.carrier
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ N.bijective_param)
    (continuous_prod_of_discrete_left.2 fun c => (N.param c).continuous)

/-- The coordinates are given by the parametrisations of the components. -/
@[simp]
theorem circlesHomeomorph_apply (p : ConnectedComponents N.carrier × Circle) :
    circlesHomeomorph N p = N.param p.1 p.2 :=
  rfl

/-- A positive arc: continuous and injective on `[-1, 1]`, and orientation preserving at `0`. -/
structure IsPositiveArc (γ : ℝ → N.carrier) : Prop where
  continuousOn : ContinuousOn γ (Icc (-1) 1)
  injOn : InjOn γ (Icc (-1) 1)
  mdifferentiableAt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ 0
  preservesAt : lineOrientation.PreservesAt N.orientation γ 0

variable {N}

/-- A positive arc lies on one circle, and there it is the exponential of an increasing
function. -/
theorem IsPositiveArc.exists_lift {γ : ℝ → N.carrier} (h : IsPositiveArc N γ) :
    ∃ (c : ConnectedComponents N.carrier) (G : ℝ → ℝ), ContinuousOn G (Icc (-1) 1) ∧
      StrictMonoOn G (Icc (-1) 1) ∧ ∀ t ∈ Icc (-1 : ℝ) 1, γ t = N.param c (Circle.exp (G t)) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  set γ' : ℝ → N.carrier := IccExtend hle fun t => γ t with hγ'
  have hγ'c : Continuous γ' := continuous_IccExtend_iff.2 h.continuousOn.domRestrict
  have hγ'e : ∀ t ∈ Icc (-1 : ℝ) 1, γ' t = γ t := fun t ht => IccExtend_of_mem _ _ ht
  set c := ConnectedComponents.mk (γ 0)
  have hmk : ∀ t, ((circlesHomeomorph N).symm (γ' t)).1 = c := fun t => by
    have h1 : ∀ x, ((circlesHomeomorph N).symm x).1 = ConnectedComponents.mk x := fun x => by
      obtain ⟨p, rfl⟩ := (circlesHomeomorph N).surjective x
      rw [Homeomorph.symm_apply_apply, circlesHomeomorph_apply, ClosedOrientedManifold.mk_param]
    rw [h1]
    refine (isPreconnected_range (ConnectedComponents.continuous_coe.comp hγ'c)).subsingleton
      ⟨t, rfl⟩ ⟨0, ?_⟩
    rw [comp_apply, hγ'e 0 (by norm_num)]
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun t => ((circlesHomeomorph N).symm (γ' t)).2, by fun_prop⟩ 0
    (Complex.arg (((circlesHomeomorph N).symm (γ' 0)).2 : Circle)) (Circle.exp_arg _)
  have hG' : ∀ t, Circle.exp (G t) = ((circlesHomeomorph N).symm (γ' t)).2 := congrFun hG
  have hγG : ∀ t, γ' t = N.param c (Circle.exp (G t)) := fun t => by
    conv_lhs => rw [← (circlesHomeomorph N).apply_symm_apply (γ' t)]
    rw [circlesHomeomorph_apply, hmk, hG']
  have hinj : InjOn G (Icc (-1) 1) := fun s hs t ht e => h.injOn hs ht (by
    rw [← hγ'e s hs, ← hγ'e t ht, hγG, hγG, e])
  refine ⟨c, G, G.continuous.continuousOn, ?_, fun t ht => by rw [← hγ'e t ht, hγG]⟩
  refine (G.continuous.continuousOn.strictMonoOn_of_injOn_Icc' hle hinj).resolve_right
    fun hanti => ?_
  -- a decreasing lift would reverse orientation at `0`
  set k : ℝ → N.carrier := fun u => N.param c (Circle.exp u) with hk
  have hkl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ k (G 0) :=
    IsLocalDiffeomorphAt.comp (hf := Manifold.isLocalDiffeomorph_circleExp (G 0))
      (hg := (N.isParam_param c).isLocalDiffeomorph _)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hGloc : (G : ℝ → ℝ) =ᶠ[𝓝 0] fun t => hkl.localInverse (γ t) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), hkl.localInverse (k (G t)) = G t :=
      G.continuous.continuousAt.eventually hkl.localInverse_eventuallyEq_left
    filter_upwards [h1, hnhds] with t ht htI
    rw [← hγ'e t htI, hγG]
    exact ht.symm
  have hG0 : k (G 0) = γ 0 := by rw [← hγ'e 0 (by norm_num), hγG]
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) G 0 := by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hGloc
    refine MDifferentiableAt.comp 0 ?_ h.mdifferentiableAt
    exact (hG0 ▸ hkl.localInverse_contMDiffAt).mdifferentiableAt hn
  have hkd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) k (G 0) := hkl.mdifferentiableAt hn
  have hγk : (k ∘ G) =ᶠ[𝓝 0] γ := by
    filter_upwards [hnhds] with t ht
    rw [comp_apply, ← hγ'e t ht, hγG]
  have hd : deriv G 0 ≤ 0 := by
    rcases eq_or_ne (deriv G 0) 0 with e | e
    · exact e.le
    · by_contra! hp
      have hgt := (hasDerivAt_iff_tendsto_slope.1
        (differentiableAt_of_deriv_ne_zero e).hasDerivAt).eventually (eventually_gt_nhds hp)
      obtain ⟨t, ht, htI, htne⟩ := (hgt.and
        (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hnhds) self_mem_nhdsWithin)).exists
      rw [slope_def_field, sub_zero] at ht
      have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      rcases lt_or_gt_of_ne htne with hlt | hlt
      · exact (div_pos_iff.1 ht).elim (fun a => absurd a.2 (by linarith))
          fun a => absurd (hanti htI h0 hlt) (by linarith [a.1])
      · exact (div_pos_iff.1 ht).elim (fun a => absurd (hanti h0 htI hlt) (by linarith [a.1]))
          fun a => absurd a.2 (by linarith)
  rcases hd.eq_or_lt with e | e
  · -- the velocity of the arc does not vanish
    obtain ⟨A, hA, -⟩ := h.preservesAt
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ 0 (1 : ℝ) = 0 := by
      rw [← hγk.mfderiv_eq, mfderiv_comp 0 hkd hdiff, mfderiv_eq_fderiv]
      show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) k (G 0) (fderiv ℝ G 0 1) = 0
      rw [fderiv_apply_one_eq_deriv, e]
      exact map_zero _
    have h2 : A (1 : ℝ) = 0 := (hA _).trans h1
    exact (one_ne_zero : (1 : ℝ) ≠ 0) ((map_eq_zero_iff A A.injective).1 h2)
  · have hexp : lineOrientation.Preserves circle.orientation Circle.exp :=
      Surface.preserves_circleExp
    have hkp : lineOrientation.PreservesAt N.orientation k (G 0) :=
      Manifold.Orientation.PreservesAt.comp (M' := circle.carrier) (o' := circle.orientation)
        (g := N.param c) ((N.isParam_param c).preserves _)
        (hexp _) ((N.isParam_param c).isLocalDiffeomorph.mdifferentiable hn _)
        (Manifold.mdifferentiableAt_circleExp _)
    have hGn : lineOrientation.PreservesAt (-lineOrientation) G 0 :=
      Manifold.Orientation.preservesAt_neg_real_of_deriv_neg rfl rfl e
    have hneg : lineOrientation.PreservesAt (-N.orientation) (k ∘ G) 0 :=
      Manifold.Orientation.PreservesAt.comp hkp.neg_neg hGn hkd hdiff
    exact h.preservesAt.not_neg (hneg.congr_of_eventuallyEq hγk)

variable (N)

/-- Pairwise disjoint positive arcs in a closed oriented one-manifold. -/
structure ArcFamily (I : Type*) where
  /-- The arcs. -/
  arc : I → ℝ → N.carrier
  /-- The arcs are positive. -/
  positive : ∀ i, IsPositiveArc N (arc i)
  /-- Different arcs do not meet. -/
  disjoint : ∀ i j, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, arc i s = arc j t → i = j

namespace ArcFamily

variable {N} {I : Type*} (A : ArcFamily N I)

/-- The circle of an arc. -/
def comp (i : I) : ConnectedComponents N.carrier := (A.positive i).exists_lift.choose

/-- An increasing lift of an arc. -/
def lift (i : I) : ℝ → ℝ := (A.positive i).exists_lift.choose_spec.choose

/-- The lift is continuous. -/
theorem continuousOn_lift (i : I) : ContinuousOn (A.lift i) (Icc (-1) 1) :=
  (A.positive i).exists_lift.choose_spec.choose_spec.1

/-- The lift is increasing. -/
theorem strictMonoOn_lift (i : I) : StrictMonoOn (A.lift i) (Icc (-1) 1) :=
  (A.positive i).exists_lift.choose_spec.choose_spec.2.1

/-- The arc is the exponential of its lift on its circle. -/
theorem arc_eq (i : I) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    A.arc i t = N.param (A.comp i) (Circle.exp (A.lift i t)) :=
  (A.positive i).exists_lift.choose_spec.choose_spec.2.2 t ht

/-- The lift takes every value between those at the ends. -/
theorem exists_lift_eq (i : I) {u : ℝ} (hu : u ∈ Icc (A.lift i (-1)) (A.lift i 1)) :
    ∃ t ∈ Icc (-1 : ℝ) 1, A.lift i t = u :=
  intermediate_value_Icc (by norm_num) (A.continuousOn_lift i) hu

/-- The circle arcs of an arc family. -/
def circleArcs : CircleArcs (ConnectedComponents N.carrier) I where
  comp := A.comp
  lo i := A.lift i (-1)
  hi i := A.lift i 1
  lo_lt_hi i := A.strictMonoOn_lift i (by norm_num) (by norm_num) (by norm_num)
  hi_lt i := by
    by_contra! hle
    obtain ⟨s, hs, hse⟩ := A.exists_lift_eq i
      (u := A.lift i (-1) + 2 * π) ⟨by linarith [pi_pos], hle⟩
    have h1 : A.arc i s = A.arc i (-1) := by
      rw [A.arc_eq i hs, A.arc_eq i (by norm_num), hse]
      exact congrArg _ (Circle.exp_add_two_pi _)
    obtain rfl := (A.positive i).injOn hs (by norm_num) h1
    linarith [pi_pos]
  disjoint i j t u ht hu hc he := by
    obtain ⟨s, hs, rfl⟩ := A.exists_lift_eq i ht
    obtain ⟨r, hr, rfl⟩ := A.exists_lift_eq j hu
    exact A.disjoint i j s hs r hr (by rw [A.arc_eq i hs, A.arc_eq j hr, hc, he])

/-- The free part: the points outside the open arcs. -/
def free : Set N.carrier := {x | ∀ i, ∀ t ∈ Ioo (-1 : ℝ) 1, A.arc i t ≠ x}

/-- The free part in the coordinates of the circles. -/
theorem preimage_free : circlesHomeomorph N ⁻¹' A.free = A.circleArcs.free := by
  ext ⟨c, z⟩
  constructor
  · intro h i u hu e
    obtain ⟨t, ht, rfl⟩ := A.exists_lift_eq i ⟨hu.1.le, hu.2.le⟩
    have ht' : t ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 fun e => hu.1.ne (by rw [← e]; rfl),
        lt_of_le_of_ne ht.2 fun e => hu.2.ne (by rw [e]; rfl)⟩
    exact h i t ht' ((A.arc_eq i ht).trans
      ((congrArg (circlesHomeomorph N) e.symm : _)))
  · intro h i t ht e
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [A.arc_eq i ht', circlesHomeomorph_apply] at e
    refine h i (A.lift i t) ⟨A.strictMonoOn_lift i (by norm_num) ht' ht.1,
      A.strictMonoOn_lift i ht' (by norm_num) ht.2⟩ ?_
    exact (circlesHomeomorph N).injective e.symm

/-- The free part in coordinates. -/
def freeHomeomorph : A.circleArcs.free ≃ₜ A.free :=
  (Homeomorph.setCongr A.preimage_free.symm).trans
    ((circlesHomeomorph N).subtype fun _ => Iff.rfl)

variable [Finite I]

/-- The arc system of the free part: the first point of an arc is its point at time `-1`, the last
its point at time `1`. -/
def boundaryArcs : BoundaryArcs A.free I :=
  A.circleArcs.boundaryArcs.map A.freeHomeomorph (Equiv.refl I)

/-- The first point of an arc. -/
theorem boundaryArcs_start (i : I) :
    (A.boundaryArcs.start i : N.carrier) = A.arc i (-1) :=
  (A.arc_eq i (by norm_num)).symm

/-- The last point of an arc. -/
theorem boundaryArcs_finish (i : I) :
    (A.boundaryArcs.finish i : N.carrier) = A.arc i 1 :=
  (A.arc_eq i (by norm_num)).symm

/-- The successor of the free arc system is that of the circle arcs, the next arc in the positive
direction. -/
theorem boundaryArcs_succ : A.boundaryArcs.succ = A.circleArcs.boundaryArcs.succ := by
  rw [boundaryArcs, BoundaryArcs.map_succ]
  ext i
  rfl

/-- The windows are the circles without arcs. -/
def windowEquiv :
    {c : ConnectedComponents N.carrier // ∀ i, A.comp i ≠ c} ≃ A.boundaryArcs.Window :=
  A.circleArcs.windowEquiv.trans
    (A.circleArcs.boundaryArcs.windowCongr A.boundaryArcs A.freeHomeomorph (Equiv.refl I)
      fun _ => rfl)

end ArcFamily

end OpenClosedTFT
