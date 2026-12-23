/-
Gluing a family of open sets along a nearness relation gives a covering.
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Simply connected spaces covered by glued sets

A family of open preconnected subsets of a metric space is glued along a relation of its indices
that is transitive at common points.  If the family has uniform room, so that each point of a
member is the centre of a ball of a fixed radius inside a related member, the glued space covers
the whole space.  Over a simply connected space this covering is a bijection when the family is
linked, so members that meet are related and every point is in a member.  This is the step from
finitely many checked incidences to a properly discontinuous action.

## Main results

* `LowDimensionalTopology.IsGluingFamily.isCoveringMap_glued`.
* `LowDimensionalTopology.IsGluingFamily.exists_mem`, `LowDimensionalTopology.IsGluingFamily.near_of_mem`.
-/

open Set Metric Topology

namespace LowDimensionalTopology

variable {X I : Type*} [PseudoMetricSpace X]

/-- Open preconnected sets with a relation of the indices that is transitive at common points,
linked, and with room `r` about every point. -/
structure IsGluingFamily (U : I → Set X) (near : I → I → Prop) (r : ℝ) : Prop where
  /-- The members are open. -/
  isOpen : ∀ i, IsOpen (U i)
  /-- The members are preconnected. -/
  isPreconnected : ∀ i, IsPreconnected (U i)
  /-- A nonempty member is related to itself. -/
  refl : ∀ i, (U i).Nonempty → near i i
  /-- The relation is symmetric. -/
  symm : ∀ i j, near i j → near j i
  /-- The relation is transitive at a common point. -/
  trans : ∀ i j k, ∀ x ∈ U i, x ∈ U j → x ∈ U k → near i j → near j k → near i k
  /-- The radius is positive. -/
  pos : 0 < r
  /-- Every point of a member is deep in a related member. -/
  room : ∀ i, ∀ x ∈ U i, ∃ j, near i j ∧ ball x r ⊆ U j
  /-- Any two members are joined by related members that meet. -/
  linked : ∀ i j, Relation.ReflTransGen (fun i j => near i j ∧ (U i ∩ U j).Nonempty) i j

namespace IsGluingFamily

variable {U : I → Set X} {near : I → I → Prop} {r : ℝ} (h : IsGluingFamily U near r)

/-- Two pointed members are identified if they have the same point and are related. -/
def setoid : Setoid (Σ i, U i) where
  r a b := (a.2 : X) = b.2 ∧ near a.1 b.1
  iseqv :=
    { refl := fun a => ⟨rfl, h.refl _ ⟨_, a.2.2⟩⟩
      symm := fun hab => ⟨hab.1.symm, h.symm _ _ hab.2⟩
      trans := fun {a b c} hab hbc => ⟨hab.1.trans hbc.1,
        h.trans _ _ _ (a.2 : X) a.2.2 (hab.1 ▸ b.2.2) ((hab.1.trans hbc.1) ▸ c.2.2) hab.2 hbc.2⟩ }

/-- The glued space. -/
def Glued : Type _ := Quotient h.setoid

instance : TopologicalSpace h.Glued := inferInstanceAs (TopologicalSpace (Quotient h.setoid))

/-- The point of the glued space given by a member and one of its points. -/
def point (i : I) (x : U i) : h.Glued := Quotient.mk _ ⟨i, x⟩

/-- The map of the glued space to the space. -/
def toSpace : h.Glued → X := Quotient.lift (fun a => (a.2 : X)) fun _ _ hab => hab.1

theorem point_eq_point {i j : I} {x : U i} {y : U j} :
    h.point i x = h.point j y ↔ (x : X) = y ∧ near i j :=
  Quotient.eq (r := h.setoid)

theorem exists_point (e : h.Glued) : ∃ i x, h.point i x = e := by
  obtain ⟨⟨i, x⟩, rfl⟩ := Quotient.exists_rep e
  exact ⟨i, x, rfl⟩

theorem continuous_point (i : I) : Continuous (h.point i) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

theorem continuous_toSpace : Continuous h.toSpace :=
  (continuous_sigma fun _ => continuous_subtype_val).quotient_lift _

theorem isOpen_image_point (i : I) {W : Set X} (hW : IsOpen W) :
    IsOpen (h.point i '' {x | (x : X) ∈ W}) := by
  refine isOpen_coinduced.2 (isOpen_sigma_iff.2 fun j => ?_)
  have e : Sigma.mk j ⁻¹' (Quotient.mk h.setoid ⁻¹' (h.point i '' {x | (x : X) ∈ W})) =
      {y : U j | (y : X) ∈ U i ∩ W ∧ near i j} := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨hxy, hij⟩ := h.point_eq_point.1 hxy
      exact ⟨hxy ▸ ⟨x.2, hx⟩, hij⟩
    · rintro ⟨⟨hy, hyW⟩, hij⟩
      exact ⟨⟨y, hy⟩, hyW, h.point_eq_point.2 ⟨rfl, hij⟩⟩
  change IsOpen (Sigma.mk j ⁻¹' (Quotient.mk h.setoid ⁻¹' (h.point i '' {x | (x : X) ∈ W})))
  rw [e]
  by_cases hij : near i j
  · simp only [hij, and_true]
    exact ((h.isOpen i).inter hW).preimage continuous_subtype_val
  · simp [hij]

/-- Every point over `x` has a representative whose member holds the ball about `x`. -/
theorem exists_roomy_point {x : X} (e : h.toSpace ⁻¹' {x}) :
    ∃ (i : I) (hb : ball x r ⊆ U i), h.point i ⟨x, hb (mem_ball_self h.pos)⟩ = e := by
  obtain ⟨i, y, he⟩ := h.exists_point e
  obtain ⟨e, hex⟩ := e
  obtain rfl : (y : X) = x := (congrArg h.toSpace he).trans hex
  obtain ⟨j, hij, hb⟩ := h.room i y y.2
  have e' : h.point j ⟨y, hb (mem_ball_self h.pos)⟩ = h.point i y :=
    h.point_eq_point.2 ⟨rfl, h.symm i j hij⟩
  exact ⟨j, hb, e'.trans he⟩

/-- The glued space covers the space. -/
theorem isCoveringMap_glued : IsCoveringMap h.toSpace := fun x => by
  have hr : (0 : ℝ) < r / 2 := half_pos h.pos
  set B := ball x (r / 2) with hB
  have hBx : ∀ y ∈ B, y ∈ ball x r := fun y hy => ball_subset_ball (by linarith [h.pos]) hy
  have hxy : ∀ y ∈ B, x ∈ ball y r := fun y hy => mem_ball'.2 (mem_ball.1 (hBx y hy))
  choose sheet hsheet hpoint using fun e => h.exists_roomy_point (x := x) e
  let : TopologicalSpace (h.toSpace ⁻¹' {x}) := ⊥
  have : DiscreteTopology (h.toSpace ⁻¹' {x}) := ⟨rfl⟩
  let f : B × (h.toSpace ⁻¹' {x}) → h.toSpace ⁻¹' B := fun p =>
    ⟨h.point (sheet p.2) ⟨p.1, hsheet p.2 (hBx _ p.1.2)⟩, p.1.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun e => ?_⟩
    · obtain ⟨hy, hij⟩ := h.point_eq_point.1 (congrArg Subtype.val hpq)
      refine Prod.ext (Subtype.ext hy) (Subtype.ext ?_)
      rw [← hpoint p.2, ← hpoint q.2]
      exact h.point_eq_point.2 ⟨rfl, hij⟩
    · obtain ⟨i, y, he⟩ := h.exists_point e
      obtain ⟨e, heB⟩ := e
      subst he
      have hy : (y : X) ∈ B := heB
      obtain ⟨j, hij, hb⟩ := h.room i y y.2
      let e₀ : h.toSpace ⁻¹' {x} := ⟨h.point j ⟨x, hb (hxy _ hy)⟩, rfl⟩
      refine ⟨(⟨y, hy⟩, e₀), Subtype.ext (h.point_eq_point.2 ⟨rfl, ?_⟩)⟩
      obtain ⟨-, hj⟩ := h.point_eq_point.1 (hpoint e₀)
      exact h.trans _ _ _ y (hsheet e₀ (hBx _ hy)) (hb (mem_ball_self h.pos)) y.2 hj
        (h.symm _ _ hij)
  have hcont : Continuous f := continuous_prod_of_discrete_right.2 fun e =>
    ((h.continuous_point _).comp
      (continuous_subtype_val.subtype_mk fun y => hsheet e (hBx _ y.2))).subtype_mk _
  have hopen : IsOpenMap f := fun s hs => by
    have hs' : ∀ e, IsOpen {y : B | (y, e) ∈ s} := fun e =>
      hs.preimage (continuous_id.prodMk continuous_const)
    have e : f '' s = Subtype.val ⁻¹' ⋃ e, h.point (sheet e) ''
        {z | (z : X) ∈ Subtype.val '' {y : B | (y, e) ∈ s}} := by
      ext z
      simp only [mem_preimage, mem_iUnion]
      constructor
      · rintro ⟨⟨y, e⟩, hp, rfl⟩
        exact ⟨e, _, ⟨y, hp, rfl⟩, rfl⟩
      · rintro ⟨e, w, ⟨y, hy, hyw⟩, hw⟩
        exact ⟨(y, e), hy, Subtype.ext ((congrArg (h.point (sheet e)) (Subtype.ext hyw)).trans hw)⟩
    rw [e]
    exact (isOpen_iUnion fun e => h.isOpen_image_point _
      (isOpen_ball.isOpenMap_subtype_val _ (hs' e))).preimage continuous_subtype_val
  refine (IsEvenlyCovered.to_isEvenlyCovered_preimage :
    IsEvenlyCovered _ x (h.toSpace ⁻¹' {x}) → _) ⟨inferInstance, B, mem_ball_self hr, isOpen_ball,
      h.continuous_toSpace.isOpen_preimage _ isOpen_ball,
      ((Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen hcont hopen).symm, fun e => ?_⟩
  obtain ⟨p, rfl⟩ := hf.2 e
  show (((Equiv.ofBijective f hf).symm (f p)).1 : X) = _
  rw [show (Equiv.ofBijective f hf).symm (f p) = p from
    (Equiv.ofBijective f hf).symm_apply_eq.2 rfl]
  rfl

/-- The glued space is connected. -/
theorem preconnectedSpace_glued : PreconnectedSpace h.Glued := by
  refine ⟨?_⟩
  have e : (univ : Set h.Glued) = ⋃ i, range (h.point i) :=
    (eq_univ_of_forall fun z => mem_iUnion.2 (h.exists_point z |>.imp fun _ ⟨x, hx⟩ =>
        ⟨x, hx⟩)).symm
  rw [e]
  refine IsPreconnected.iUnion_of_reflTransGen (fun i => ?_) fun i j => ?_
  · have : PreconnectedSpace (U i) := isPreconnected_iff_preconnectedSpace.1 (h.isPreconnected i)
    exact isPreconnected_range (h.continuous_point i)
  · refine Relation.ReflTransGen.mono ?_ i j (h.linked i j)
    intro i j hij
    obtain ⟨x, hxi, hxj⟩ := hij.2
    have e' : h.point i ⟨x, hxi⟩ = h.point j ⟨x, hxj⟩ := h.point_eq_point.2 ⟨rfl, hij.1⟩
    exact ⟨h.point i ⟨x, hxi⟩, mem_range_self _, ⟨x, hxj⟩, e'.symm⟩

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Over a simply connected space the glued space maps bijectively. -/
theorem bijective_toSpace (i : I) (hi : (U i).Nonempty) : Function.Bijective h.toSpace := by
  obtain ⟨x, hx⟩ := hi
  have := h.preconnectedSpace_glued
  have hc := h.isCoveringMap_glued
  obtain ⟨σ, ⟨hσ₀, hσ⟩, -⟩ := hc.existsUnique_continuousMap_lifts (ContinuousMap.id X) x
    (h.point i ⟨x, hx⟩) rfl
  have hsec : ∀ z, h.toSpace (σ z) = z := fun z => congrFun hσ z
  have hid : σ ∘ h.toSpace = id :=
    hc.eq_of_comp_eq (σ.continuous.comp hc.continuous) continuous_id
      (funext fun e => hsec _) (h.point i ⟨x, hx⟩) hσ₀
  exact ⟨Function.LeftInverse.injective (congrFun hid), fun z => ⟨σ z, hsec z⟩⟩

include h in
/-- Every point lies in a member. -/
theorem exists_mem (i : I) (hi : (U i).Nonempty) (x : X) : ∃ j, x ∈ U j := by
  obtain ⟨e, rfl⟩ := (h.bijective_toSpace i hi).2 x
  obtain ⟨j, y, rfl⟩ := h.exists_point e
  exact ⟨j, y.2⟩

include h in
/-- Members that meet are related. -/
theorem near_of_mem {i j : I} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) : near i j :=
  (h.point_eq_point.1 ((h.bijective_toSpace i ⟨x, hi⟩).1
    (a₁ := h.point i ⟨x, hi⟩) (a₂ := h.point j ⟨x, hj⟩) rfl)).2

end IsGluingFamily

end LowDimensionalTopology
