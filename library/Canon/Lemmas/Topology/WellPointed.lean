/-
Well-pointed spaces and their reduced suspensions.
-/
import Canon.Lemmas.RelativeCohomology.Cylinder
import Canon.Lemmas.Topology.SuspensionHomotopy

/-!
# Well-pointed spaces

The reduced suspension of a pointed space has the expected cohomology only when the base point
is well placed.  A pointed space is called well-pointed here when its base point is closed and
has an open neighbourhood `V` which a deformation of the whole space, fixing the base point and
mapping `V` into itself at all times, contracts to the base point.  Discrete spaces are
well-pointed, and the reduced suspension of a well-pointed space is well-pointed: the
neighbourhood is the image of the points `(x, t)` with `x ∈ V`, `t < 1/3` or `t > 2/3`, and the
deformation combines the given one with a deformation of the interval which pushes `[0, 1/3)` to
`0` and `(2/3, 1]` to `1`.

## Main definitions

* `PointedTopCat.IsWellPointed X`: the pointed space `X` is well-pointed.
* `unitInterval.endsSqueeze`: the deformation of the unit interval.
* `PointedTopCat.suspensionEnds X V`: the neighbourhood of the base point of the suspension.

## Main results

* `PointedTopCat.isWellPointed_of_discreteTopology`.
* `PointedTopCat.exists_suspension_deformation`: the deformation of the suspension.
* `PointedTopCat.IsWellPointed.suspension`, `PointedTopCat.IsWellPointed.iteratedSuspension`.
-/

universe u

open unitInterval CategoryTheory

namespace unitInterval

/-- A deformation of the unit interval which fixes the two ends, and ends at a map sending
`[0, 1/3)` to `0` and `(2/3, 1]` to `1`: at time `s` the point `t` goes to `t + s (2 t - 1)`, cut
off to the interval. -/
noncomputable def endsSqueeze : C(I × I, I) :=
  ⟨fun z => Set.projIcc (0 : ℝ) 1 zero_le_one (z.2 + z.1 * (2 * z.2 - 1)), by fun_prop⟩

/-- The value of the deformation, as a real number. -/
theorem coe_endsSqueeze (s t : I) :
    (endsSqueeze (s, t) : ℝ) = max 0 (min 1 ((t : ℝ) + s * (2 * t - 1))) :=
  Set.coe_projIcc (0 : ℝ) 1 zero_le_one _

/-- The deformation starts at the identity. -/
theorem endsSqueeze_zero_left (t : I) : endsSqueeze (0, t) = t := by
  refine Subtype.ext ?_
  rw [coe_endsSqueeze]
  have h0 := t.2.1
  have h1 := t.2.2
  simp [h0, h1]

/-- The deformation fixes `0`. -/
theorem endsSqueeze_zero_right (s : I) : endsSqueeze (s, 0) = 0 := by
  refine Subtype.ext ?_
  rw [coe_endsSqueeze]
  have h0 := s.2.1
  simp [h0]

/-- The deformation fixes `1`. -/
theorem endsSqueeze_one_right (s : I) : endsSqueeze (s, 1) = 1 := by
  refine Subtype.ext ?_
  rw [coe_endsSqueeze]
  have h0 := s.2.1
  have h : min (1 : ℝ) (((1 : I) : ℝ) + s * (2 * ((1 : I) : ℝ) - 1)) = 1 := by
    rw [min_eq_left]
    simp only [Set.Icc.coe_one]
    nlinarith
  rw [h]
  simp

/-- The deformation keeps `[0, 1/3)` in itself. -/
theorem coe_endsSqueeze_lt (s : I) {t : I} (h : (t : ℝ) < 1 / 3) :
    (endsSqueeze (s, t) : ℝ) < 1 / 3 := by
  rw [coe_endsSqueeze]
  have h0 := s.2.1
  refine max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) ?_)
  nlinarith

/-- The deformation keeps `(2/3, 1]` in itself. -/
theorem lt_coe_endsSqueeze (s : I) {t : I} (h : 2 / 3 < (t : ℝ)) :
    2 / 3 < (endsSqueeze (s, t) : ℝ) := by
  rw [coe_endsSqueeze]
  have h0 := s.2.1
  refine lt_of_lt_of_le (lt_min (by norm_num) ?_) (le_max_right _ _)
  nlinarith

/-- The deformation ends at a map which sends `[0, 1/3)` to `0`. -/
theorem endsSqueeze_one_left_of_lt {t : I} (h : (t : ℝ) < 1 / 3) : endsSqueeze (1, t) = 0 := by
  refine Subtype.ext ?_
  rw [coe_endsSqueeze]
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  rw [h1]
  have h2 : (t : ℝ) + 1 * (2 * t - 1) ≤ 0 := by linarith
  rw [min_eq_right (le_trans h2 zero_le_one), max_eq_left h2]
  rfl

/-- The deformation ends at a map which sends `(2/3, 1]` to `1`. -/
theorem endsSqueeze_one_left_of_gt {t : I} (h : 2 / 3 < (t : ℝ)) : endsSqueeze (1, t) = 1 := by
  refine Subtype.ext ?_
  rw [coe_endsSqueeze]
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  rw [h1]
  have h2 : (1 : ℝ) ≤ (t : ℝ) + 1 * (2 * t - 1) := by linarith
  rw [min_eq_left h2, max_eq_right zero_le_one]

end unitInterval

namespace PointedTopCat

/-- A pointed space is *well-pointed*, in the sense used for the suspension isomorphism, when
its base point is closed and has an open neighbourhood `V` together with a deformation `h` of
the space, starting at the identity, which fixes the base point, maps `V` into `V` at all
times, and ends at a map sending `V` to the base point. -/
def IsWellPointed (X : PointedTopCat.{u}) : Prop :=
  IsClosed ({X.pt} : Set X.right) ∧
    ∃ (V : Set X.right) (h : C(I × X.right, X.right)), IsOpen V ∧ X.pt ∈ V ∧
      (∀ x, h (0, x) = x) ∧ (∀ t, h (t, X.pt) = X.pt) ∧ (∀ t, ∀ x ∈ V, h (t, x) ∈ V) ∧
      ∀ x ∈ V, h (1, x) = X.pt

/-- A discrete pointed space is well-pointed: the base point is open and closed. -/
theorem isWellPointed_of_discreteTopology (X : PointedTopCat.{u}) [DiscreteTopology X.right] :
    X.IsWellPointed :=
  ⟨isClosed_discrete _, {X.pt}, ⟨fun z => z.2, continuous_snd⟩, isOpen_discrete _, rfl,
    fun _ => rfl, fun _ => rfl, fun _ _ hx => hx, fun _ hx => hx⟩

/-- The neighbourhood of the base point of the reduced suspension of `X` given by a
neighbourhood `V` of the base point of `X`: the image of the points `(x, t)` with `x ∈ V`,
`t < 1/3` or `t > 2/3`. -/
def suspensionEnds (X : PointedTopCat.{u}) (V : Set X.right) : Set (suspension.obj X).right :=
  (fun p : X.right × I => (Quot.mk _ p : (suspension.obj X).right)) ''
    AlgebraicTopology.cylinderEnds V

/-- The collapsed set lies in the part of the cylinder near the ends. -/
theorem mem_cylinderEnds_of_suspensionCollapsed (X : PointedTopCat.{u}) {V : Set X.right}
    (hV : X.pt ∈ V) {p : X.right × I} (hp : SuspensionCollapsed X.pt p) :
    p ∈ AlgebraicTopology.cylinderEnds V := by
  rcases hp with h | h | h
  · exact Or.inl (by rw [h]; exact hV)
  · exact Or.inr (Or.inl (by rw [h]; norm_num))
  · exact Or.inr (Or.inr (by rw [h]; norm_num))

/-- A point of the cylinder gives a point of the neighbourhood `suspensionEnds X V` exactly
when it lies in the part of the cylinder near the ends. -/
theorem mk_mem_suspensionEnds_iff (X : PointedTopCat.{u}) {V : Set X.right} (hV : X.pt ∈ V)
    (p : X.right × I) :
    (Quot.mk _ p : (suspension.obj X).right) ∈ suspensionEnds X V ↔
      p ∈ AlgebraicTopology.cylinderEnds V := by
  constructor
  · rintro ⟨p', hp', h⟩
    rcases (suspension_mk_eq_mk_iff X p' p).1 h with rfl | ⟨-, h2⟩
    · exact hp'
    · exact mem_cylinderEnds_of_suspensionCollapsed X hV h2
  · exact fun hp => ⟨p, hp, rfl⟩

/-- The base point of the suspension lies in `suspensionEnds X V`. -/
theorem pt_mem_suspensionEnds (X : PointedTopCat.{u}) {V : Set X.right} (hV : X.pt ∈ V) :
    (suspension.obj X).pt ∈ suspensionEnds X V :=
  (mk_mem_suspensionEnds_iff X hV (X.pt, 0)).2
    (mem_cylinderEnds_of_suspensionCollapsed X hV (Or.inl rfl))

/-- The neighbourhood `suspensionEnds X V` is open when `V` is. -/
theorem isOpen_suspensionEnds (X : PointedTopCat.{u}) {V : Set X.right} (hVo : IsOpen V)
    (hV : X.pt ∈ V) : IsOpen (suspensionEnds X V) := by
  refine (isQuotientMap_quot_mk (r := fun p q : X.right × I =>
    SuspensionCollapsed X.pt p ∧ SuspensionCollapsed X.pt q)).isOpen_preimage.1 ?_
  have h : (fun p : X.right × I => (Quot.mk _ p : (suspension.obj X).right)) ⁻¹'
      suspensionEnds X V = AlgebraicTopology.cylinderEnds V :=
    Set.ext fun p => mk_mem_suspensionEnds_iff X hV p
  exact h ▸ AlgebraicTopology.isOpen_cylinderEnds hVo

/-- The base point of the reduced suspension is closed when the base point of the space is. -/
theorem isClosed_singleton_suspension_pt (X : PointedTopCat.{u})
    (hX : IsClosed ({X.pt} : Set X.right)) :
    IsClosed ({(suspension.obj X).pt} : Set (suspension.obj X).right) := by
  refine (isQuotientMap_quot_mk (r := fun p q : X.right × I =>
    SuspensionCollapsed X.pt p ∧ SuspensionCollapsed X.pt q)).isClosed_preimage.1 ?_
  have h : (fun p : X.right × I => (Quot.mk _ p : (suspension.obj X).right)) ⁻¹'
      {(suspension.obj X).pt} =
      (Prod.fst ⁻¹' {X.pt}) ∪ ((Prod.snd ⁻¹' {0}) ∪ (Prod.snd ⁻¹' {1})) :=
    Set.ext fun p => suspension_mk_eq_pt_iff X p
  exact h ▸ (hX.preimage continuous_fst).union
    ((isClosed_singleton.preimage continuous_snd).union
      (isClosed_singleton.preimage continuous_snd))

/-- **The deformation of the suspension.**  Let `h` be a deformation of `X` which fixes the
base point, maps the neighbourhood `V` of the base point into itself and ends at a map sending
`V` to the base point.  Then there is a deformation of the reduced suspension of `X` with the
same properties for the neighbourhood `suspensionEnds X V` of its base point. -/
theorem exists_suspension_deformation (X : PointedTopCat.{u}) {V : Set X.right}
    (h : C(I × X.right, X.right)) (h0 : ∀ x, h (0, x) = x)
    (hpt : ∀ t, h (t, X.pt) = X.pt) (hVV : ∀ t, ∀ x ∈ V, h (t, x) ∈ V)
    (h1 : ∀ x ∈ V, h (1, x) = X.pt) :
    ∃ K : C(I × (suspension.obj X).right, (suspension.obj X).right),
      (∀ z, K (0, z) = z) ∧ (∀ t, K (t, (suspension.obj X).pt) = (suspension.obj X).pt) ∧
      (∀ t, ∀ z ∈ suspensionEnds X V, K (t, z) ∈ suspensionEnds X V) ∧
      ∀ z ∈ suspensionEnds X V, K (1, z) = (suspension.obj X).pt := by
  obtain ⟨K, hK⟩ := exists_suspension_lift X X
    ⟨fun z => (h (z.1, z.2.1), endsSqueeze (z.1, z.2.2)), by fun_prop⟩ (by
      rintro t ⟨x, s⟩ (hx | hs | hs)
      · exact Or.inl (by rw [show x = X.pt from hx]; exact hpt t)
      · exact Or.inr (Or.inl (by rw [show s = 0 from hs]; exact endsSqueeze_zero_right t))
      · exact Or.inr (Or.inr (by rw [show s = 1 from hs]; exact endsSqueeze_one_right t)))
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro z
    induction z using Quot.ind with
    | mk p =>
      obtain ⟨x, s⟩ := p
      rw [hK]
      change (Quot.mk _ (h (0, x), endsSqueeze (0, s)) : (suspension.obj X).right) = _
      rw [h0, endsSqueeze_zero_left]
  · intro t
    change K (t, Quot.mk _ (X.pt, 0)) = Quot.mk _ (X.pt, 0)
    rw [hK]
    change (Quot.mk _ (h (t, X.pt), endsSqueeze (t, 0)) : (suspension.obj X).right) = _
    rw [hpt, endsSqueeze_zero_right]
  · rintro t _ ⟨⟨x, s⟩, hp, rfl⟩
    change K (t, Quot.mk _ (x, s)) ∈ _
    rw [hK]
    refine ⟨_, ?_, rfl⟩
    rcases hp with hx | hs | hs
    · exact Or.inl (hVV t x hx)
    · exact Or.inr (Or.inl (coe_endsSqueeze_lt t hs))
    · exact Or.inr (Or.inr (lt_coe_endsSqueeze t hs))
  · rintro _ ⟨⟨x, s⟩, hp, rfl⟩
    change K (1, Quot.mk _ (x, s)) = _
    rw [hK]
    refine (suspension_mk_eq_pt_iff X _).2 ?_
    rcases hp with hx | hs | hs
    · exact Or.inl (h1 x hx)
    · exact Or.inr (Or.inl (endsSqueeze_one_left_of_lt hs))
    · exact Or.inr (Or.inr (endsSqueeze_one_left_of_gt hs))

/-- The reduced suspension of a well-pointed space is well-pointed. -/
theorem IsWellPointed.suspension {X : PointedTopCat.{u}} (hX : X.IsWellPointed) :
    (suspension.obj X).IsWellPointed := by
  obtain ⟨hcl, V, h, hVo, hV, h0, hpt, hVV, h1⟩ := hX
  obtain ⟨K, hK0, hKpt, hKV, hK1⟩ := exists_suspension_deformation X h h0 hpt hVV h1
  exact ⟨isClosed_singleton_suspension_pt X hcl, suspensionEnds X V, K,
    isOpen_suspensionEnds X hVo hV, pt_mem_suspensionEnds X hV, hK0, hKpt, hKV, hK1⟩

/-- The iterated reduced suspensions of a well-pointed space are well-pointed. -/
theorem IsWellPointed.iteratedSuspension {X : PointedTopCat.{u}} (hX : X.IsWellPointed)
    (n : ℕ) : ((iteratedSuspension n).obj X).IsWellPointed := by
  induction n with
  | zero => exact hX
  | succ n ih => exact ih.suspension

end PointedTopCat
