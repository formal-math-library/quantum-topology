import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Canon.Other.Proofs.Lemmas.Topology.GaugePotential
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# A representation of the complement of six curves in the coordinate planes

Let two curves lie in each coordinate plane as in the link of a Y-graph: one of three Borromean
rings and one of three leaves, each given by a function that is positive inside it. Crossing the
disc of a curve permutes five letters, and near each point these rules give a function on the
eight octants, one gauge of a system on the complement of the curves in space and in the sphere.
The permutations are chosen so that they are consistent along the axes and so that their products
along the longitudes, the leaves being framed `±1`, are one: they present the binary icosahedral
group as a quotient of the group of the complement, modulo its centre.

## Main definitions

* `Canon.PoincareStar.Sides`: the functions giving the six curves;
* `Canon.PoincareStar.Sides.gauges`, `Canon.PoincareStar.Sides.sphereGauges`: the gauges.
-/

noncomputable section

open Set Topology Filter

namespace Canon.PoincareStar

open UnknotTube (V)
open SphereThree (northPole)

/-! ### The permutations -/

/-- Crossing the near part of the disc of a node's oval. -/
def negLabel : Fin 3 → Equiv.Perm (Fin 5) :=
  ![⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩,
    ⟨![1, 3, 0, 4, 2], ![2, 0, 4, 1, 3], by decide, by decide⟩,
    ⟨![1, 4, 3, 0, 2], ![3, 0, 4, 2, 1], by decide, by decide⟩]

/-- Crossing the far part of the disc of a node's oval, or the disc of a leaf. -/
def posLabel : Fin 3 → Equiv.Perm (Fin 5) :=
  ![⟨![4, 3, 0, 2, 1], ![2, 4, 3, 1, 0], by decide, by decide⟩,
    ⟨![2, 4, 1, 0, 3], ![3, 2, 0, 4, 1], by decide, by decide⟩,
    ⟨![3, 2, 4, 1, 0], ![4, 3, 1, 0, 2], by decide, by decide⟩]

/-- The consistency along the axis through the node. -/
theorem label_square (m : Fin 3) (σ : Bool) :
    negLabel (m + 2) * (bif σ then posLabel m else negLabel m) =
      (bif σ then posLabel m else negLabel m) * posLabel (m + 2) := by
  revert m σ
  decide

/-- The product along the longitude of a node's oval is one. -/
theorem label_longitude (j : Fin 3) :
    negLabel (j + 1) * posLabel j * (posLabel (j + 1))⁻¹ = 1 := by
  revert j
  decide

/-- The labels of the leaves are not trivial. -/
theorem posLabel_ne_one (j : Fin 3) : posLabel j ≠ 1 := by
  revert j
  decide

/-! ### Discs and steps -/

/-- The side of each coordinate plane on which a point lies; a point on the plane counts below. -/
def octant (p : V) : Fin 3 → Bool := fun k => decide (0 < p k)

/-- An octant is near `z` when it agrees with `z` off the planes through `z`. -/
def IsNear (z : V) (s : Fin 3 → Bool) : Prop := ∀ k, z k ≠ 0 → s k = octant z k


/-- Nearby points lie on the same side of a plane off the point. -/
theorem eventually_octant_eq {α : Type*} [TopologicalSpace α] {f : α → V} {a : α} {l : Filter α}
    (hl : l ≤ 𝓝 a) (hf : ContinuousAt f a) {k : Fin 3} (hk : f a k ≠ 0) :
    ∀ᶠ y in l, octant (f y) k = octant (f a) k := by
  have hc : ContinuousAt (fun y => f y k) a := (PiLp.continuous_apply 2 _ k).continuousAt.comp hf
  refine hl ?_
  rcases hk.lt_or_gt with h | h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
    simp [octant, not_lt.2 h.le, not_lt.2 (le_of_lt hy)]
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
    simp [octant, h, hy]

theorem continuousAt_ofSphereThree {x : SphereThree} (hx : x ≠ northPole) :
    ContinuousAt ofSphereThree x :=
  continuousOn_ofSphereThree.continuousAt
    (isOpen_compl_singleton.mem_nhds (show x ∈ ({northPole}ᶜ : Set SphereThree) from hx))

/-- For each coordinate plane two functions, positive inside the ring and inside the leaf in it.
The leaf of a plane misses the axis along which the ring of that plane crosses the next one, and
on the positive axis of a leaf no ring but its own is met. -/
structure Sides where
  node : Fin 3 → V → ℝ
  leaf : Fin 3 → V → ℝ
  continuous_node : ∀ k, Continuous (node k)
  continuous_leaf : ∀ k, Continuous (leaf k)
  leaf_axis : ∀ (m : Fin 3) (z : V), z (m + 1) = 0 → z (m + 2) = 0 →
    ¬ 0 < leaf (m + 2) z ∧ (0 < node (m + 1) z → 0 < node (m + 2) z ∧ ¬ 0 < leaf (m + 1) z) ∧
      (0 < leaf (m + 1) z → 0 < z m)
  norm_le_of_side : ∀ (k : Fin 3) (z : V), z k = 0 → 0 ≤ node k z ∨ 0 ≤ leaf k z → ‖z‖ ≤ 50

namespace Sides

variable (S : Sides)

/-- The six curves. -/
def curves : Set V := {p | ∃ k, p k = 0 ∧ (S.node k p = 0 ∨ S.leaf k p = 0)}

theorem isClosed_curves : IsClosed S.curves := by
  have h : S.curves = ⋃ k : Fin 3,
      {p | p k = 0} ∩ ({p | S.node k p = 0} ∪ {p | S.leaf k p = 0}) := by
    ext p
    simp [curves]
  rw [h]
  exact isClosed_iUnion_of_finite fun k => (isClosed_eq (PiLp.continuous_apply 2 _ k)
    continuous_const).inter ((isClosed_eq (S.continuous_node k) continuous_const).union
    (isClosed_eq (S.continuous_leaf k) continuous_const))

/-- Crossing the plane of the coordinate `k` near `z` upwards, on the side `σ` of the next
coordinate. -/
def step (k : Fin 3) (z : V) (σ : Bool) : Equiv.Perm (Fin 5) :=
  (if 0 < S.node k z then bif σ then posLabel (k + 1) else negLabel (k + 1) else 1) *
    if 0 < S.leaf k z then posLabel (k + 2) else 1

/-- On the axis `m` the steps commute with the change of label. -/
theorem step_square {z : V} (m : Fin 3) (h₁ : z (m + 1) = 0) (h₂ : z (m + 2) = 0) {σ : Bool}
    (hσ : z m ≠ 0 → σ = octant z m) :
    S.step (m + 1) z false * S.step (m + 2) z σ = S.step (m + 2) z σ * S.step (m + 1) z true := by
  have e1 : ∀ m : Fin 3, m + 1 + 1 = m + 2 := by decide
  have e2 : ∀ m : Fin 3, m + 1 + 2 = m := by decide
  have e3 : ∀ m : Fin 3, m + 2 + 1 = m := by decide
  have e4 : ∀ m : Fin 3, m + 2 + 2 = m + 1 := by decide
  obtain ⟨hl₂, hn, hl₁⟩ := S.leaf_axis m z h₁ h₂
  simp only [step, if_neg hl₂, mul_one, e1, e2, e3]
  by_cases ht : 0 < S.node (m + 1) z
  · obtain ⟨hn', hl'⟩ := hn ht
    simpa only [if_pos ht, if_pos hn', if_neg hl', mul_one, cond_false, cond_true] using
      label_square m σ
  · simp only [if_neg ht, one_mul]
    by_cases hL : 0 < S.leaf (m + 1) z
    · have hm := hl₁ hL
      obtain rfl : σ = true := (hσ hm.ne').trans (decide_eq_true hm)
      split_ifs <;> simp
    · simp [if_neg hL]

/-- The label of an octant near `z`, counted from the one below all the planes through `z`. -/
def labelAt (z : V) (s : Fin 3 → Bool) : Equiv.Perm (Fin 5) :=
  (if s 0 ∧ z 0 = 0 then S.step 0 z (octant z 1) else 1) *
    (if s 1 ∧ z 1 = 0 then S.step 1 z (octant z 2) else 1) *
    if s 2 ∧ z 2 = 0 then S.step 2 z (s 0) else 1

/-- Crossing one of the planes through `z` multiplies the label by the S.step. -/
theorem labelAt_update {z : V} {s : Fin 3 → Bool} (hs : IsNear z s) (k : Fin 3) (hz : z k = 0)
    (hk : s k = false) :
    S.labelAt z (Function.update s k true) = S.labelAt z s * S.step k z (s (k + 1)) := by
  have hoct : ∀ i, z i = 0 → octant z i = false := fun i h => by simp [octant, h]
  have hnear : ∀ i, s i = false ∨ z i ≠ 0 → s i = octant z i := fun i h => by
    by_cases hi : z i = 0
    · rcases h with h | h
      · rw [h, hoct i hi]
      · exact absurd hi h
    · exact hs i hi
  fin_cases k <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at hz hk ⊢
  · -- the first plane
    simp only [labelAt, hz, Function.update_self,
      Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide), hk, zero_add]
    by_cases h1 : s 1 = true ∧ z 1 = 0 <;> by_cases h2 : s 2 = true ∧ z 2 = 0
    all_goals simp only [h1, h2, Bool.false_eq_true, false_and, and_self, if_true, if_false,
      one_mul, mul_one]
    · have q₂ := S.step_square (z := z) 1 (show z 2 = 0 from h2.2) (show z (1 + 2) = 0 from hz)
        (σ := true) fun h => absurd h1.2 h
      have q₁ := S.step_square (z := z) 2 (show z (2 + 1) = 0 from hz)
          (show z (2 + 2) = 0 from h1.2)
        (σ := octant z 2) fun _ => rfl
      change S.step 2 z false * S.step 0 z true = S.step 0 z true * S.step 2 z true at q₂
      change S.step 0 z false * S.step 1 z _ = S.step 1 z _ * S.step 0 z true at q₁
      rw [hoct 1 h1.2, q₁, mul_assoc, ← q₂, mul_assoc]
    · have q₁ := S.step_square (z := z) 2 (show z (2 + 1) = 0 from hz)
          (show z (2 + 2) = 0 from h1.2)
        (σ := octant z 2) fun _ => rfl
      change S.step 0 z false * S.step 1 z _ = S.step 1 z _ * S.step 0 z true at q₁
      rw [hoct 1 h1.2, q₁]
    · have h1' : s 1 = octant z 1 := hnear 1 (by
        by_cases h : s 1 = true
        · exact .inr fun h' => h1 ⟨h, h'⟩
        · exact .inl (by simpa using h))
      have q₂ := S.step_square (z := z) 1 (show z 2 = 0 from h2.2) (show z (1 + 2) = 0 from hz)
        (σ := octant z 1) fun _ => rfl
      change S.step 2 z false * S.step 0 z _ = S.step 0 z _ * S.step 2 z true at q₂
      rw [h1', q₂]
    · have h1' : s 1 = octant z 1 := hnear 1 (by
        by_cases h : s 1 = true
        · exact .inr fun h' => h1 ⟨h, h'⟩
        · exact .inl (by simpa using h))
      rw [h1']
  · -- the second plane
    simp only [labelAt, hz, Function.update_self,
      Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), hk, and_self, if_true,
      Bool.false_eq_true, false_and, if_false, mul_one, show (1 : Fin 3) + 1 = 2 from rfl]
    by_cases h2 : s 2 = true ∧ z 2 = 0
    · have q₀ := S.step_square (z := z) 0 (show z (0 + 1) = 0 from hz)
          (show z (0 + 2) = 0 from h2.2)
        (σ := s 0) (hs 0)
      change S.step 1 z false * S.step 2 z _ = S.step 2 z _ * S.step 1 z true at q₀
      rw [if_pos h2, hoct 2 h2.2, h2.1, mul_assoc, mul_assoc, q₀]
    · rw [if_neg h2, mul_one, hnear 2 (by
        by_cases h : s 2 = true
        · exact .inr fun h' => h2 ⟨h, h'⟩
        · exact .inl (by simpa using h)), mul_one]
  · -- the third plane
    simp [labelAt, hz, hk, mul_assoc, show (2 : Fin 3) + 1 = 0 from rfl]

/-- Where the gauge at `z` is used: no new plane is met and no new disc. -/
def gaugeSet (z : V) : Set V :=
  {x | ∀ k, (z k ≠ 0 → 0 < x k * z k) ∧
    (z k = 0 → 0 < S.node k x * S.node k z ∧ 0 < S.leaf k x * S.leaf k z)}

theorem isOpen_gaugeSet (z : V) : IsOpen (S.gaugeSet z) := by
  have h : S.gaugeSet z = ⋂ k : Fin 3, {x | (z k ≠ 0 → 0 < x k * z k) ∧
      (z k = 0 → 0 < S.node k x * S.node k z ∧ 0 < S.leaf k x * S.leaf k z)} := by
    ext x
    simp [gaugeSet]
  rw [h]
  refine isOpen_iInter_of_finite fun k => ?_
  by_cases hk : z k = 0
  · simp only [hk, ne_eq, not_true_eq_false, false_implies, true_and, forall_const]
    exact (isOpen_lt continuous_const ((S.continuous_node k).mul continuous_const)).inter
      (isOpen_lt continuous_const ((S.continuous_leaf k).mul continuous_const))
  · simp only [ne_eq, hk, not_false_eq_true, forall_const, false_implies, and_true]
    exact isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ k).mul continuous_const)

theorem mem_gaugeSet_self {z : V} (hz : z ∉ S.curves) : z ∈ S.gaugeSet z := fun _ =>
  ⟨mul_self_pos.2, fun h => ⟨mul_self_pos.2 fun h' => hz ⟨_, h, .inl h'⟩,
    mul_self_pos.2 fun h' => hz ⟨_, h, .inr h'⟩⟩⟩

/-- A point where the gauge at `z` is used lies on the side of `z` of each plane off `z`. -/
theorem isNear_octant {z x : V} (hx : x ∈ S.gaugeSet z) : IsNear z (octant x) := fun k hk => by
  simp only [octant]
  congr 1
  refine propext ⟨fun h => ?_, fun h => ?_⟩ <;> nlinarith [(hx k).1 hk]

/-- Where two S.gauges are used, their labels differ by a constant. -/
theorem labelAt_eq_mul {z x : V} (hx : x ∈ S.gaugeSet z) {s : Fin 3 → Bool} (hs : IsNear x s) :
    S.labelAt z s = S.labelAt z (octant x) * S.labelAt x s := by
  have hpos : ∀ {a b : ℝ}, 0 < a * b → (0 < a ↔ 0 < b) := fun h =>
    ⟨fun ha => (pos_iff_pos_of_mul_pos h).1 ha, fun hb => (pos_iff_pos_of_mul_pos h).2 hb⟩
  have hstep : ∀ k, x k = 0 → z k = 0 ∧ ∀ σ, S.step k z σ = S.step k x σ := fun k hk => by
    have hz : z k = 0 := by
      by_contra h
      simpa [hk] using (hx k).1 h
    obtain ⟨h₁, h₂⟩ := (hx k).2 hz
    exact ⟨hz, fun σ => by simp only [step, hpos h₁, hpos h₂]⟩
  have hoct : ∀ k, x k = 0 → octant x k = false := fun k h => by simp [octant, h]
  have hnz : ∀ s', IsNear x s' → IsNear z s' := fun s' h k hk => by
    have hxk : x k ≠ 0 := fun h0 => hk (hstep k h0).1
    rw [h k hxk]
    exact S.isNear_octant hx k hk
  -- one plane at a time
  have hflip : ∀ s' : Fin 3 → Bool, IsNear x s' → ∀ k, (s' k = octant x k) →
      S.labelAt z (Function.update s' k (s k)) =
        S.labelAt z s' * if s k ∧ x k = 0 then S.step k x (s' (k + 1)) else 1 := by
    intro s' hs' k hk
    by_cases h : s k ∧ x k = 0
    · rw [if_pos h, h.1, ← (hstep k h.2).2]
      exact S.labelAt_update (hnz s' hs') k (hstep k h.2).1 (hk.trans (hoct k h.2))
    · rw [if_neg h, mul_one]
      congr 1
      refine Function.update_eq_self_iff.2 ?_
      by_cases hxk : x k = 0
      · rw [hk, hoct k hxk]
        simpa [hxk] using h
      · rw [hk, hs k hxk]
  have hup : ∀ s' : Fin 3 → Bool, IsNear x s' → ∀ k, IsNear x (Function.update s' k (s k)) :=
    fun s' h k i hi => by
      by_cases hik : i = k
      · subst hik; rw [Function.update_self, hs i hi]
      · rw [Function.update_of_ne hik, h i hi]
  have h₀ : IsNear x (octant x) := fun _ _ => rfl
  let s₁ := Function.update (octant x) 0 (s 0)
  let s₂ := Function.update s₁ 1 (s 1)
  have e : Function.update s₂ 2 (s 2) = s := by
    funext i
    fin_cases i <;> simp [s₂, s₁]
  conv_lhs => rw [← e]
  rw [hflip s₂ (hup _ (hup _ h₀ 0) 1) 2 (by simp [s₂, s₁]),
    hflip s₁ (hup _ h₀ 0) 1 (by simp [s₁]), hflip _ h₀ 0 rfl]
  show _ = S.labelAt z (octant x) * (_ * _ * _)
  simp [s₂, s₁, mul_assoc]

/-- The S.gauges on the complement of the six ovals. -/
def gauges : LocalGauges ↥S.curvesᶜ (Equiv.Perm (Fin 5)) ↥S.curvesᶜ where
  baseSet z := Subtype.val ⁻¹' S.gaugeSet z
  isOpen_baseSet z := (S.isOpen_gaugeSet z).preimage continuous_subtype_val
  exists_mem x := ⟨x, S.mem_gaugeSet_self x.2⟩
  gauge z x := S.labelAt z (octant x)
  eventually_eq z w x hx := by
    filter_upwards [continuousAt_subtype_val.preimage_mem_nhds
      ((S.isOpen_gaugeSet x).mem_nhds (S.mem_gaugeSet_self x.2))] with y hy
    rw [S.labelAt_eq_mul hx.1 (S.isNear_octant hy), S.labelAt_eq_mul hx.2 (S.isNear_octant hy)]
    simp [mul_assoc]

/-- The gauge at a point takes the value one there. -/
theorem labelAt_octant (x : V) : S.labelAt x (octant x) = 1 := by
  have : ∀ k, ¬ (octant x k = true ∧ x k = 0) := fun k h => by simp [octant, h.2] at h
  simp [labelAt, this]

/-- Near a point on one plane alone the label is one below the plane and the S.step above. -/
theorem labelAt_of_near {x : V} {s : Fin 3 → Bool} (k : Fin 3) (hk : x k = 0)
    (hs : ∀ i, i ≠ k → s i = octant x i) :
    S.labelAt x s = if s k then S.step k x (octant x (k + 1)) else 1 := by
  cases h : s k
  · rw [if_neg (by simp), show s = octant x from funext fun i => by
      by_cases hi : i = k
      · subst hi; simp [h, octant, hk]
      · exact hs i hi, S.labelAt_octant]
  · rw [if_pos rfl, show s = Function.update (octant x) k true from funext fun i => by
      by_cases hi : i = k
      · subst hi; simp [h]
      · rw [Function.update_of_ne hi]; exact hs i hi,
      S.labelAt_update (fun _ _ => rfl) k hk (by simp [octant, hk]), S.labelAt_octant, one_mul]

/-- Far out no disc is crossed. -/
theorem labelAt_eq_one {p : V} (hp : 50 < ‖p‖) (s : Fin 3 → Bool) : S.labelAt p s = 1 := by
  have hstep : ∀ k, p k = 0 → ∀ σ, S.step k p σ = 1 := fun k hk σ => by
    rw [step, if_neg fun h => hp.not_ge (S.norm_le_of_side _ _ hk (.inl h.le)),
      if_neg fun h => hp.not_ge (S.norm_le_of_side _ _ hk (.inr h.le)), one_mul]
  have hf : ∀ (k : Fin 3) (c : Bool) (σ : Bool),
      (if c ∧ p k = 0 then S.step k p σ else 1) = 1 := fun k c σ =>
    ite_eq_right_iff.2 fun h => hstep k h.2 σ
  simp only [labelAt, hf, one_mul]

/-- The S.gauges on the complement of the ovals in the sphere, one of them about infinity. -/
def sphereGauges : LocalGauges ↥(toSphereThree '' S.curves)ᶜ (Equiv.Perm (Fin 5))
    (Option ↥S.curvesᶜ) where
  baseSet c := Subtype.val ⁻¹' c.elim (toSphereThree '' Metric.closedBall 0 50)ᶜ
    fun z => toSphereThree '' S.gaugeSet z
  isOpen_baseSet c := by
    refine IsOpen.preimage continuous_subtype_val ?_
    cases c
    · exact ((isCompact_closedBall _ _).image continuous_toSphereThree).isClosed.isOpen_compl
    · exact isOpenEmbedding_toSphereThree.isOpenMap _ (S.isOpen_gaugeSet _)
  exists_mem x := by
    by_cases hx : (x : SphereThree) = northPole
    · exact ⟨none, fun ⟨p, _, hp⟩ => toSphereThree_ne_northPole p (hp.trans hx)⟩
    · have h : ofSphereThree x ∈ S.curvesᶜ := fun h =>
        x.2 ⟨_, h, toSphereThree_ofSphereThree hx⟩
      exact ⟨some ⟨_, h⟩, _, S.mem_gaugeSet_self h, toSphereThree_ofSphereThree hx⟩
  gauge c x := c.elim 1 fun z => S.labelAt z (octant (ofSphereThree x))
  eventually_eq c d x hx := by
    have key : ∀ {z : ↥S.curvesᶜ}, (x : SphereThree) ∈ toSphereThree '' S.gaugeSet z →
        ∃ p, p ∈ S.gaugeSet z ∧ p ∉ S.curves ∧ toSphereThree p = x ∧
          ∀ᶠ y : ↥(toSphereThree '' S.curves)ᶜ in 𝓝 x,
            S.labelAt z (octant (ofSphereThree y)) =
              S.labelAt z (octant p) * S.labelAt p (octant (ofSphereThree y)) := by
      rintro z ⟨p, hp, he⟩
      have hpc : p ∉ S.curves := fun h => x.2 ⟨p, h, he⟩
      refine ⟨p, hp, hpc, he, ?_⟩
      have hc : ContinuousAt (fun y : ↥(toSphereThree '' S.curves)ᶜ => ofSphereThree y) x :=
        (continuousAt_ofSphereThree (by rw [← he]; exact toSphereThree_ne_northPole p)).comp
          continuousAt_subtype_val
      filter_upwards [hc.preimage_mem_nhds ((S.isOpen_gaugeSet p).mem_nhds
        (by rw [← he, ofSphereThree_toSphereThree]; exact S.mem_gaugeSet_self hpc))] with y hy
      exact S.labelAt_eq_mul hp (S.isNear_octant hy)
    have hfar : ∀ {z : ↥S.curvesᶜ}, (x : SphereThree) ∈ toSphereThree '' S.gaugeSet z →
        (x : SphereThree) ∉ toSphereThree '' Metric.closedBall 0 50 →
        ∀ᶠ y : ↥(toSphereThree '' S.curves)ᶜ in 𝓝 x,
          S.labelAt z (octant (ofSphereThree y)) = S.labelAt z (octant (ofSphereThree x)) := by
      intro z hz hn
      obtain ⟨p, -, -, he, hev⟩ := key hz
      have hp : 50 < ‖p‖ := lt_of_not_ge fun h => hn ⟨p, by simpa using h, he⟩
      filter_upwards [hev] with y hy
      rw [hy, S.labelAt_eq_one hp, mul_one, ← he, ofSphereThree_toSphereThree]
    rcases c with _ | z <;> rcases d with _ | w
    · exact Eventually.of_forall fun y => rfl
    · filter_upwards [hfar hx.2 hx.1] with y hy
      simp [hy]
    · filter_upwards [hfar hx.1 hx.2] with y hy
      simp [hy]
    · obtain ⟨p, -, -, he, h₁⟩ := key (z := z) hx.1
      obtain ⟨p', -, -, he', h₂⟩ := key (z := w) hx.2
      obtain rfl : p' = p := toSphereThree_injective (he'.trans he.symm)
      filter_upwards [h₁, h₂] with y hy hy'
      show S.labelAt z _ * (S.labelAt w _)⁻¹ = S.labelAt z _ * (S.labelAt w _)⁻¹
      rw [hy, hy', ← he, ofSphereThree_toSphereThree]
      simp [mul_assoc]

/-- The S.inclusion of the complement in space. -/
def inclusion : C(↥S.curvesᶜ, ↥(toSphereThree '' S.curves)ᶜ) where
  toFun p := ⟨toSphereThree p, fun ⟨_, hq, he⟩ => p.2 (toSphereThree_injective he ▸ hq)⟩
  continuous_toFun := (continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _

/-- Potentials of the S.gauges in the sphere and of those in space are the same along maps into
space. -/
theorem isPotential_inclusion_iff {Y : Type*} [TopologicalSpace Y] (f : C(Y, ↥S.curvesᶜ))
    (h : Y → Equiv.Perm (Fin 5)) :
    (S.sphereGauges.comap (S.inclusion.comp f)).IsPotential h ↔ (S.gauges.comap f).IsPotential h :=
        by
  have hmem : ∀ z y, (f y : V) ∈ S.gaugeSet z ↔
      toSphereThree (f y) ∈ toSphereThree '' S.gaugeSet z := fun z y =>
    toSphereThree_injective.mem_set_image.symm
  constructor <;> intro hh
  · intro z y hy
    have := hh (some z) y ((hmem z y).1 hy)
    simpa [LocalGauges.comap, sphereGauges, inclusion, gauges, ofSphereThree_toSphereThree]
      using this
  · refine .of_exists fun y => ⟨some (f y), (hmem _ y).1 (S.mem_gaugeSet_self (f y).2), ?_⟩
    have := hh (f y) y (S.mem_gaugeSet_self (f y).2)
    simpa [LocalGauges.comap, sphereGauges, inclusion, gauges, ofSphereThree_toSphereThree]
      using this

end Sides

end Canon.PoincareStar
