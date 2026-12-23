/-
The total linking of the circles of a stack of two tangles without arcs.
-/
import Canon.Lemmas.TangleSkeleton.Reparam
import Canon.Lemmas.TangleSkeleton.Ends
import Canon.Lemmas.Knot.PushoffLinkingNumber

/-!
# The total linking of a stack of two tangles without arcs

When a tangle `T` is the stack of a tangle `T₁` on a tangle `T₂`, all three without arcs, the
sum of the Gauss linking integrals of the ordered pairs of distinct circles of `T` is the sum
of those of `T₁` and of `T₂`: the circles of `T₁`, raised by the height of `T₂`, and the
circles of `T₂` form a link with the oriented image of `T`, a raised circle of `T₁` and a circle
of `T₂` lie on different sides of a horizontal plane, and the linking integrals of the circles
of `T₁` do not change when they are raised together.

## Main definitions

* `Tangle.stackLink`: the link of the raised circles of `T₁` and of the circles of `T₂`.

## Main statements

* `Tangle.iUnion_range_unitTangent_stackLink`: its points, with their unit tangents, form the
  oriented image of the stack.
* `Tangle.sum_linkingIntegral_stackLink`: the total linking of this link.
* `Tangle.IsStack.sum_linkingIntegral`: the total linking is additive on stacks.
-/

open Set Function Real
open scoped ContDiff Manifold

namespace Tangle

variable {X₁ X₂ X : TangleSkeleton}

/-- The closed curves of a stack of `T₁` on `T₂`: the circles of `T₁`, raised by the height of
`T₂`, followed by the circles of `T₂`. -/
noncomputable def stackCurve (T₁ : Tangle X₁) (T₂ : Tangle X₂)
    (i : Fin (X₁.circles + X₂.circles)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Fin.addCases (fun i => T₁.circ i (Circle.exp t) + !₂[0, 0, T₂.height])
    (fun j => T₂.circ j (Circle.exp t)) i

theorem stackCurve_castAdd (T₁ : Tangle X₁) (T₂ : Tangle X₂) (i : Fin X₁.circles) :
    stackCurve T₁ T₂ (Fin.castAdd _ i) =
      fun t => T₁.circ i (Circle.exp t) + !₂[0, 0, T₂.height] :=
  funext fun _ => Fin.addCases_left i

theorem stackCurve_natAdd (T₁ : Tangle X₁) (T₂ : Tangle X₂) (j : Fin X₂.circles) :
    stackCurve T₁ T₂ (Fin.natAdd _ j) = fun t => T₂.circ j (Circle.exp t) :=
  funext fun _ => Fin.addCases_right j

/-- The third coordinate of a raised point. -/
theorem add_vec_apply_two (p : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    (p + !₂[0, 0, h]) 2 = p 2 + h := by
  simp

/-- A raised circle of the upper tangle lies above the level of the height of the lower
tangle, and a circle of the lower tangle below it. -/
theorem lt_stackCurve_castAdd (T₁ : Tangle X₁) (T₂ : Tangle X₂) (i : Fin X₁.circles) (t : ℝ) :
    T₂.height < stackCurve T₁ T₂ (Fin.castAdd _ i) t 2 := by
  rw [stackCurve_castAdd, add_vec_apply_two]
  linarith [(T₁.circ_mem i (Circle.exp t)).2.2.1]

theorem stackCurve_natAdd_lt (T₁ : Tangle X₁) (T₂ : Tangle X₂) (j : Fin X₂.circles) (t : ℝ) :
    stackCurve T₁ T₂ (Fin.natAdd _ j) t 2 < T₂.height := by
  rw [stackCurve_natAdd]
  exact (T₂.circ_mem j (Circle.exp t)).2.2.2

theorem contDiff_stackCurve (T₁ : Tangle X₁) (T₂ : Tangle X₂)
    (i : Fin (X₁.circles + X₂.circles)) : ContDiff ℝ ∞ (stackCurve T₁ T₂ i) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [stackCurve_castAdd]
    exact (T₁.circ_contDiff i).add contDiff_const
  · rw [stackCurve_natAdd]
    exact T₂.circ_contDiff j

theorem periodic_stackCurve (T₁ : Tangle X₁) (T₂ : Tangle X₂)
    (i : Fin (X₁.circles + X₂.circles)) : Periodic (stackCurve T₁ T₂ i) (2 * π) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [stackCurve_castAdd]
    intro t
    show T₁.circ i (Circle.exp (t + 2 * π)) + _ = T₁.circ i (Circle.exp t) + _
    rw [Circle.exp_add_two_pi]
  · rw [stackCurve_natAdd]
    intro t
    show T₂.circ j (Circle.exp (t + 2 * π)) = T₂.circ j (Circle.exp t)
    rw [Circle.exp_add_two_pi]

/-- The link of a stack of `T₁` on `T₂`: the circles of `T₁`, raised by the height of `T₂`,
followed by the circles of `T₂`. -/
noncomputable def stackLink (T₁ : Tangle X₁) (T₂ : Tangle X₂) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (X₁.circles + X₂.circles) :=
  Knot.Link.ofContDiff (stackCurve T₁ T₂) (contDiff_stackCurve T₁ T₂) (periodic_stackCurve T₁ T₂)
    (fun i t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [stackCurve_castAdd]
        have h : deriv (fun t => T₁.circ i (Circle.exp t) + !₂[0, 0, T₂.height]) t =
            deriv (fun t => T₁.circ i (Circle.exp t)) t := deriv_add_const _
        rw [h]
        exact T₁.circ_deriv_ne_zero i t
      · rw [stackCurve_natAdd]
        exact T₂.circ_deriv_ne_zero j t)
    (fun i j s t => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · rw [stackCurve_castAdd, stackCurve_castAdd]
        intro h
        have h' : T₁.circ i (Circle.exp s) = T₁.circ j (Circle.exp t) := add_right_cancel h
        obtain rfl := T₁.eq_of_circ_eq h'
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (T₁.injective_circ i h')
        exact ⟨rfl, k, by rw [hk]; ring⟩
      · intro h
        have h1 := lt_stackCurve_castAdd T₁ T₂ i s
        have h2 := stackCurve_natAdd_lt T₁ T₂ j t
        rw [h] at h1
        exact absurd h1 (not_lt.2 h2.le)
      · intro h
        have h1 := stackCurve_natAdd_lt T₁ T₂ i s
        have h2 := lt_stackCurve_castAdd T₁ T₂ j t
        rw [h] at h1
        exact absurd h1 (not_lt.2 h2.le)
      · rw [stackCurve_natAdd, stackCurve_natAdd]
        intro h
        obtain rfl := T₂.eq_of_circ_eq h
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (T₂.injective_circ i h)
        exact ⟨rfl, k, by rw [hk]; ring⟩)

theorem stackLink_apply (T₁ : Tangle X₁) (T₂ : Tangle X₂) (i : Fin (X₁.circles + X₂.circles)) :
    (stackLink T₁ T₂ i : ℝ → EuclideanSpace ℝ (Fin 3)) = stackCurve T₁ T₂ i := rfl

/-- The link of a stack of two tangles of one width lies in the box of this width whose height
is the sum of the two heights. -/
theorem stackLink_mem {T₁ : Tangle X₁} {T₂ : Tangle X₂} {w : ℝ} (h₁ : T₁.width = w)
    (h₂ : T₂.width = w) (i : Fin (X₁.circles + X₂.circles)) (t : ℝ) :
    stackLink T₁ T₂ i t ∈ tangleBoxInterior w (T₁.height + T₂.height) := by
  rw [stackLink_apply]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · have hm := T₁.circ_mem i (Circle.exp t)
    rw [h₁] at hm
    rw [stackCurve_castAdd]
    refine ⟨by simpa using hm.1, by simpa using hm.2.1, ?_, ?_⟩
    · rw [add_vec_apply_two]
      linarith [hm.2.2.1, T₂.height_pos]
    · rw [add_vec_apply_two]
      linarith [hm.2.2.2]
  · have hm := T₂.circ_mem j (Circle.exp t)
    rw [h₂] at hm
    rw [stackCurve_natAdd]
    exact ⟨hm.1, hm.2.1, hm.2.2.1, by linarith [hm.2.2.2, T₁.height_pos]⟩

/-- The points of the link of a stack, with their unit tangents, form the raised oriented image
of the upper tangle together with the oriented image of the lower tangle, when the two tangles
have no arcs. -/
theorem iUnion_range_unitTangent_stackLink (T₁ : Tangle X₁) (T₂ : Tangle X₂) (a₁ : X₁.arcs = 0)
    (a₂ : X₂.arcs = 0) :
    (⋃ i, range (unitTangent fun t => stackLink T₁ T₂ i t)) =
      (fun q => (q.1 + !₂[0, 0, T₂.height], q.2)) '' T₁.orientedImage ∪ T₂.orientedImage := by
  have e1 : ∀ (i : Fin X₁.circles) (t : ℝ),
      unitTangent (fun t => stackLink T₁ T₂ (Fin.castAdd _ i) t) t =
        ((unitTangent (fun t => T₁.circ i (Circle.exp t)) t).1 + !₂[0, 0, T₂.height],
          (unitTangent (fun t => T₁.circ i (Circle.exp t)) t).2) := by
    intro i t
    rw [← unitTangent_add_const]
    exact congrArg (fun c => unitTangent c t) (stackCurve_castAdd T₁ T₂ i)
  have e2 : ∀ (j : Fin X₂.circles) (t : ℝ),
      unitTangent (fun t => stackLink T₁ T₂ (Fin.natAdd _ j) t) t =
        unitTangent (fun t => T₂.circ j (Circle.exp t)) t := fun j t =>
    congrArg (fun c => unitTangent c t) (stackCurve_natAdd T₁ T₂ j)
  ext q
  constructor
  · intro hq
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    clear hq
    revert t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> intro t
    · rw [e1]
      exact Or.inl ⟨_, T₁.unitTangent_circ_mem i t, rfl⟩
    · rw [e2]
      exact Or.inr (T₂.unitTangent_circ_mem j t)
  · rintro (⟨p, hp, rfl⟩ | hq)
    · obtain ⟨i, u, rfl⟩ := T₁.exists_circ_of_mem_orientedImage a₁ hp
      exact mem_iUnion.2 ⟨Fin.castAdd _ i, u, e1 i u⟩
    · obtain ⟨j, u, rfl⟩ := T₂.exists_circ_of_mem_orientedImage a₂ hq
      exact mem_iUnion.2 ⟨Fin.natAdd _ j, u, e2 j u⟩

/-- The total linking of the link of a stack is the sum of the total linkings of the two
tangles: a raised circle of the upper tangle and a circle of the lower tangle lie on different
sides of a horizontal plane, and the circles of the upper tangle are raised together. -/
theorem sum_linkingIntegral_stackLink (T₁ : Tangle X₁) (T₂ : Tangle X₂) :
    (∑ i, ∑ j, if i = j then 0 else
      Knot.linkingIntegral (stackLink T₁ T₂ i) (stackLink T₁ T₂ j)) =
      (∑ i, ∑ j, if i = j then 0 else
        Knot.linkingIntegral (T₁.circleLink i) (T₁.circleLink j)) +
      ∑ i, ∑ j, if i = j then 0 else
        Knot.linkingIntegral (T₂.circleLink i) (T₂.circleLink j) := by
  have hc : ∀ i, ContDiff ℝ 2 (stackCurve T₁ T₂ i) := fun i =>
    (contDiff_stackCurve T₁ T₂ i).of_le (by norm_cast)
  have hne : ∀ (i : Fin X₁.circles) (j : Fin X₂.circles),
      (Fin.castAdd X₂.circles i : Fin (X₁.circles + X₂.circles)) ≠ Fin.natAdd X₁.circles j := by
    intro i j e
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have z1 : ∀ (i : Fin X₁.circles) (j : Fin X₂.circles),
      Knot.linkingIntegral (stackLink T₁ T₂ (Fin.natAdd _ j)) (stackLink T₁ T₂ (Fin.castAdd _ i)) =
        0 := fun i j =>
    Knot.linkingIntegral_eq_zero_of_apply_two_lt (hc _) (hc _) (periodic_stackCurve T₁ T₂ _)
      (periodic_stackCurve T₁ T₂ _) (stackCurve_natAdd_lt T₁ T₂ j) (lt_stackCurve_castAdd T₁ T₂ i)
  have z2 : ∀ (i : Fin X₁.circles) (j : Fin X₂.circles),
      Knot.linkingIntegral (stackLink T₁ T₂ (Fin.castAdd _ i)) (stackLink T₁ T₂ (Fin.natAdd _ j)) =
        0 := fun i j => by
    rw [← z1 i j]
    exact Knot.linkingIntegral_symm ((hc _).of_le (by norm_num)) ((hc _).of_le (by norm_num))
      fun s t e => hne i j ((stackLink T₁ T₂).injective e).1
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := Finset.univ)
      (f := fun j : Fin X₂.circles => if Fin.castAdd X₂.circles i = Fin.natAdd X₁.circles j then 0
        else Knot.linkingIntegral (stackLink T₁ T₂ (Fin.castAdd _ i))
          (stackLink T₁ T₂ (Fin.natAdd _ j)))
      (fun j _ => by rw [if_neg (hne i j), z2 i j]), add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (congrArg _ hij)]
    · rw [if_neg hij, if_neg fun e => hij (Fin.castAdd_injective _ _ e)]
      have e : ∀ i : Fin X₁.circles, (stackLink T₁ T₂ (Fin.castAdd _ i) :
          ℝ → EuclideanSpace ℝ (Fin 3)) = T₁.circleLink.translate !₂[0, 0, T₂.height] i :=
        fun i => stackCurve_castAdd T₁ T₂ i
      rw [e i, e j]
      exact (T₁.circleLink.translate_isotopic _).linkingIntegral_eq hij
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := Finset.univ)
      (f := fun j : Fin X₁.circles => if Fin.natAdd X₁.circles i = Fin.castAdd X₂.circles j then 0
        else Knot.linkingIntegral (stackLink T₁ T₂ (Fin.natAdd _ i))
          (stackLink T₁ T₂ (Fin.castAdd _ j)))
      (fun j _ => by rw [if_neg (hne j i).symm, z1 j i]), zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (congrArg _ hij)]
    · rw [if_neg hij, if_neg fun e => hij (Fin.natAdd_injective _ _ e)]
      have e : ∀ i : Fin X₂.circles, (stackLink T₁ T₂ (Fin.natAdd _ i) :
          ℝ → EuclideanSpace ℝ (Fin 3)) = T₂.circleLink i := fun i => stackCurve_natAdd T₁ T₂ i
      rw [e i, e j]

/-- **The total linking is additive on stacks**: when `T` is the stack of `T₁` on `T₂` and the
three tangles have no arcs, the sum of the Gauss linking integrals of the ordered pairs of
distinct circles of `T` is the sum of those of `T₁` and of `T₂`. -/
theorem IsStack.sum_linkingIntegral {T₁ : Tangle X₁} {T₂ : Tangle X₂} {T : Tangle X}
    (hst : T₁.IsStack T₂ T) (a₁ : X₁.arcs = 0) (a₂ : X₂.arcs = 0) (a : X.arcs = 0) :
    (∑ i, ∑ j, if i = j then 0 else Knot.linkingIntegral (T.circleLink i) (T.circleLink j)) =
      (∑ i, ∑ j, if i = j then 0 else
        Knot.linkingIntegral (T₁.circleLink i) (T₁.circleLink j)) +
      ∑ i, ∑ j, if i = j then 0 else
        Knot.linkingIntegral (T₂.circleLink i) (T₂.circleLink j) := by
  obtain ⟨hw₁, hw₂, -, himg⟩ := hst
  have hK : T.orientedImage = (ofLink T.width (T₁.height + T₂.height) T.width_pos
      (add_pos T₁.height_pos T₂.height_pos) (stackLink T₁ T₂)
      (stackLink_mem hw₁ hw₂)).orientedImage := by
    rw [himg, orientedImage_ofLink, iUnion_range_unitTangent_stackLink T₁ T₂ a₁ a₂]
  rw [sum_linkingIntegral_eq_of_orientedImage_eq a rfl hK, circleLink_ofLink]
  exact sum_linkingIntegral_stackLink T₁ T₂

end Tangle
