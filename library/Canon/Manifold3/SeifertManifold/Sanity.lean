/-
Tests for the Seifert manifolds `M(g, b; α₁/β₁, …, α_k/β_k)`.
-/
import Canon.Manifold3.SeifertManifold
import Canon.Manifold3.DehnFilling.Sanity
import Canon.Manifold3.LensSpace
import Canon.Lemmas.Knot.SeifertLinkComplement
import Canon.Lemmas.Manifold3.AnnulusOuterFilling
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingAnnulus
import Canon.Lemmas.Manifold3.DehnFillingExists
import Canon.Lemmas.Manifold3.DehnFillingHausdorff
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.HandleTorus
import Canon.Lemmas.Manifold3.PantsFilling
import Canon.Lemmas.Manifold3.PantsMiddleZero
import Canon.Lemmas.Manifold3.TwoHoleFilling
import Canon.Lemmas.Surgery.SolidTorusLensSpace
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.Topology.NotHomeomorph

/-!
# Tests for `Manifold3.IsSeifertManifold`

A slope is a rational number `r = α/β`, in lowest terms with `β > 0`.

* The base: the `n + 2` circles `boundaryCircle n i` are the whole boundary of the holed annulus
  (`boundary_eq_iUnion_boundaryTorus`), pairwise disjoint (`disjoint_boundaryTorus`), and each has
  the domain on its left (`boundaryCircle_turns_left_iff`).
* The genus: the gluing is a pairing without fixed points of the tori over the circles that it
  uses (`not_genusGluing_self`, `genusGluing.unique`, `exists_genusGluing_iff`), it reverses the
  orientation of tori (`genusGluing_orientation_reversing`), and it reverses fibres exactly over
  crosscaps (`genusGluing.snd_eq`); this is the gluing of which `M(g, b; r)` is the quotient
  (`exists_isSeifertManifold_and_genusGluing`).
* For every genus, number of boundary tori and list of slopes the manifold exists
  (`exists_isSeifertManifold`), is unique (`IsSeifertManifold.iff_nonempty_homeomorph`), compact,
  Hausdorff and not empty.
* Genus zero is the Dehn filling of a planar domain times the circle
  (`isSeifertManifold_genus_zero_iff`); a missing slope is `0`
  (`isSeifertManifold_append_zero_iff`); two slopes give back the filling of the annulus with
  holes (`isSeifertManifold_pair_iff`).
* `M(0, 0; r₁, r₂)` is the three-sphere exactly when `α₁β₂ + α₂β₁ = ±1`
  (`isSeifertManifold_zero_sphere_iff`), its fundamental group is cyclic of that order;
  `M(0, 0; p/a)` is `L(p, a)`, `M(0, 0; )` is `S² × S¹`, `M(0, 1; r)` is the solid torus,
  `M(0, 2; )` is annulus times circle, and `M(0, 0; r₁, 0, r₂)` is the sphere under the same
  condition as `M(0, 0; r₁, r₂)` (`isSeifertManifold_middle_zero_sphere_iff`).
* `M(0, b; r₁ + n, r₂ - n)` is `M(0, b; r₁, r₂)` (`isSeifertManifold_shift_iff`) and so
  `M(0, b; r, n)` is `M(0, b; r + n)` (`isSeifertManifold_intCast_right_iff`): this rules out
  `α₁β₂ - α₂β₁ = ±1` as the criterion (`minus_criterion_not_invariant`).
* The complement of the trefoil is the interior of `M(0, 1; 2/3, -1/2)`
  (`exists_isSeifertManifold_trefoil_homeomorph`), and in general the second slope of a torus
  knot complement has the minus sign (`isSeifertManifold_torusKnot_slope_sign`).
* `M(1, 0; )` is the three-torus (`isSeifertManifold_genus_one_iff`) and `M(-1, 1; )` the twisted
  interval bundle over the Klein bottle (`IsSeifertManifold.exists_isQuotientMap_crosscap`).
-/

namespace Manifold3

open Set Metric Topology

/-! ### The annulus with holes -/

/-- The annulus with no hole is the annulus `1/4 ≤ |x| ≤ 2`. -/
theorem holedAnnulus_zero : holedAnnulus 0 = closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4) := by
  simp [holedAnnulus]

/-- The annuli with holes are compact. -/
instance compactSpace_holedAnnulus (b : ℕ) : CompactSpace (holedAnnulus b) :=
  isCompact_iff_compactSpace.mp
    (((isCompact_closedBall (0 : ℂ) _).diff isOpen_ball).diff
      (isOpen_iUnion fun _ => isOpen_ball))

/-- The points of the annulus with `b` holes are the points `x` with `1/4 ≤ |x| ≤ 2` at distance
at least `1/(4b)` from the centres of the holes. -/
theorem mem_holedAnnulus {b : ℕ} {x : ℂ} : x ∈ holedAnnulus b ↔
    (1 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 2) ∧ ∀ j : Fin b, 1 / (4 * (b : ℝ)) ≤ ‖x - holeCentre b j‖ := by
  simp only [holedAnnulus, mem_sdiff, mem_closedBall_zero_iff, not_lt, mem_iUnion, mem_ball,
    not_exists, dist_eq_norm, sub_zero]
  rw [and_comm (a := ‖x‖ ≤ 2)]

/-- The points of the annulus with holes are not `0`. -/
theorem ne_zero_of_mem_holedAnnulus {b : ℕ} {x : ℂ} (hx : x ∈ holedAnnulus b) : x ≠ 0 := by
  intro h
  have := (mem_holedAnnulus.1 hx).1.1
  rw [h, norm_zero] at this
  norm_num at this

/-! ### The holes -/

/-- The closed discs of the holes lie strictly between the two boundary circles of the annulus:
their points have norm between `1/2` and `1`. -/
theorem norm_of_mem_closedBall_holeCentre {b : ℕ} (j : Fin b) {x : ℂ}
    (hx : x ∈ closedBall (holeCentre b j) (1 / (4 * (b : ℝ)))) : 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
  rw [mem_closedBall, dist_eq_norm] at hx
  have hρ := holeRadius_le b j
  have hρ0 : (0 : ℝ) ≤ 1 / (4 * b) := by positivity
  have hs1 : ‖holeCentre b j‖ ≤ 3 / 4 := by
    rw [norm_holeCentre, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    nlinarith
  have hs2 : 1 / (4 * (b : ℝ)) + 1 / 2 ≤ ‖holeCentre b j‖ := by
    rw [norm_holeCentre, Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  have h1 := norm_sub_norm_le (holeCentre b j) x
  rw [norm_sub_rev] at h1
  have h2 := norm_sub_norm_le x (holeCentre b j)
  constructor <;> linarith

/-- The closed discs of the holes are pairwise disjoint: the annulus with `b` holes has `b`
holes. -/
theorem disjoint_closedBall_holeCentre {b : ℕ} {j k : Fin b} (hjk : j ≠ k) :
    Disjoint (closedBall (holeCentre b j) (1 / (4 * (b : ℝ))))
      (closedBall (holeCentre b k) (1 / (4 * (b : ℝ)))) := by
  apply closedBall_disjoint_closedBall
  rw [dist_eq_norm]
  exact two_mul_holeRadius_lt_norm_sub hjk

/-! ### The product with the circle -/

/-- The centres of the `b + 1` round holes that the annulus with `b` holes has as a subset of the
closed disc of radius `2` about `0`: the point `0` for the central hole, and the points
`holeCentre b j`. -/
noncomputable def discHoleCentre (b : ℕ) (j : Option (Fin b)) : ℂ :=
  j.elim 0 (holeCentre b)

/-- The radii of the `b + 1` round holes that the annulus with `b` holes has as a subset of the
closed disc of radius `2` about `0`: the radius `1/4` for the central hole, and `1/(4b)` for the
others. -/
noncomputable def discHoleRadius (b : ℕ) (j : Option (Fin b)) : ℝ :=
  j.elim (1 / 4) fun _ => 1 / (4 * (b : ℝ))

/-- The annulus with `b` holes is the closed disc of radius `2` about `0` with `b + 1` round
holes. -/
theorem mem_holedAnnulus_iff_forall_discHole {b : ℕ} (z : ℂ) :
    z ∈ holedAnnulus b ↔
      ‖z - 0‖ ≤ 2 ∧ ∀ j, discHoleRadius b j ≤ ‖z - discHoleCentre b j‖ := by
  rw [mem_holedAnnulus, Option.forall]
  simp only [discHoleRadius, discHoleCentre, Option.elim_none, Option.elim_some, sub_zero]
  tauto

/-- The radii of the holes are positive. -/
theorem discHoleRadius_pos (b : ℕ) (j : Option (Fin b)) : 0 < discHoleRadius b j := by
  cases j with
  | none => exact by norm_num [discHoleRadius]
  | some j =>
    have hb : (0 : ℝ) < b := by exact_mod_cast Fin.pos j
    show (0 : ℝ) < 1 / (4 * (b : ℝ))
    positivity

/-- The centre of a hole lies at distance more than `1/4 + 1/(4b)` from `0`: the closed disc of
the hole does not meet the closed disc of radius `1/4` about `0`. -/
theorem add_lt_norm_holeCentre (b : ℕ) (j : Fin b) :
    1 / 4 + 1 / (4 * (b : ℝ)) < ‖holeCentre b j‖ := by
  have hρ := holeRadius_le b j
  have hρ0 : (0 : ℝ) ≤ 1 / (4 * b) := by positivity
  rw [norm_holeCentre]
  apply Real.lt_sqrt_of_sq_lt
  nlinarith

/-- The closed discs of the holes lie in the open disc of radius `2` about `0`. -/
theorem norm_discHoleCentre_add_lt (b : ℕ) (j : Option (Fin b)) :
    ‖discHoleCentre b j - 0‖ + discHoleRadius b j < 2 := by
  cases j with
  | none => exact by norm_num [discHoleRadius, discHoleCentre]
  | some j =>
    have h := (norm_of_mem_closedBall_holeCentre j
      (mem_closedBall_self (by positivity : (0 : ℝ) ≤ 1 / (4 * (b : ℝ))))).2
    have hρ := holeRadius_le b j
    show ‖holeCentre b j - 0‖ + 1 / (4 * (b : ℝ)) < 2
    rw [sub_zero]
    linarith

/-- The closed discs of the `b + 1` holes are pairwise disjoint. -/
theorem discHoleRadius_add_lt {b : ℕ} {j k : Option (Fin b)} (hjk : j ≠ k) :
    discHoleRadius b j + discHoleRadius b k < ‖discHoleCentre b j - discHoleCentre b k‖ := by
  cases j with
  | none =>
    cases k with
    | none => exact absurd rfl hjk
    | some k =>
      show 1 / 4 + 1 / (4 * (b : ℝ)) < ‖(0 : ℂ) - holeCentre b k‖
      rw [zero_sub, norm_neg]
      exact add_lt_norm_holeCentre b k
  | some j =>
    cases k with
    | none =>
      show 1 / (4 * (b : ℝ)) + 1 / 4 < ‖holeCentre b j - 0‖
      rw [sub_zero, add_comm]
      exact add_lt_norm_holeCentre b j
    | some k =>
      have hρ0 : (0 : ℝ) ≤ 1 / (4 * b) := by positivity
      have h := (disjoint_closedBall_closedBall_iff hρ0 hρ0).1
        (disjoint_closedBall_holeCentre (b := b) (j := j) (k := k) fun h => hjk (congrArg some h))
      rw [dist_eq_norm] at h
      exact h

/-- Property. The product of the annulus with `b` holes and the circle, the space that is filled,
is a 3-manifold with boundary. -/
theorem isTopologicalManifold_holedAnnulus_prod_circle (b : ℕ) :
    TopManifold.IsTopologicalManifold 3 (holedAnnulus b × Circle) :=
  TopManifold.isTopologicalManifold_prod_circle_of_roundHoles two_pos (discHoleRadius_pos b)
    mem_holedAnnulus_iff_forall_discHole (norm_discHoleCentre_add_lt b)
    fun _ _ hjk => discHoleRadius_add_lt hjk

/-- Value. The boundary of the product of the annulus with `b` holes and the circle consists of
`b + 2` tori: the tori over the outer circle `|x| = 2`, over the inner circle `|x| = 1/4` and over
the circles of the `b` holes. -/
theorem boundary_holedAnnulus_prod_circle (b : ℕ) :
    TopManifold.boundary 3 (holedAnnulus b × Circle) =
      {x | ‖(x.1 : ℂ)‖ = 2 ∨ ‖(x.1 : ℂ)‖ = 1 / 4 ∨
        ∃ j : Fin b, ‖(x.1 : ℂ) - holeCentre b j‖ = 1 / (4 * (b : ℝ))} := by
  rw [TopManifold.boundary_prod_circle_of_roundHoles two_pos (discHoleRadius_pos b)
    mem_holedAnnulus_iff_forall_discHole (norm_discHoleCentre_add_lt b)
    fun _ _ hjk => discHoleRadius_add_lt hjk]
  ext x
  simp only [mem_ofPred_eq, sub_zero, Option.exists, discHoleRadius, discHoleCentre,
    Option.elim_none, Option.elim_some]


/-! ### The boundary circles -/

/-- The outer circle, the first boundary circle, is `u ↦ 2 u`. -/
theorem coe_boundaryCircle_zero (n : ℕ) (u : Circle) :
    (boundaryCircle n 0 u : ℂ) = ((2 : ℝ) : ℂ) * (u : ℂ) := rfl

/-- The inner circle, the second boundary circle, is `u ↦ u⁻¹ / 4`. -/
theorem coe_boundaryCircle_one (n : ℕ) (u : Circle) :
    (boundaryCircle n 1 u : ℂ) = ((1 / 4 : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ) := rfl

/-- The circle of the `j`-th hole is `u ↦ c + u⁻¹ / (4n)`. -/
theorem coe_boundaryCircle_succ_succ (n : ℕ) (j : Fin n) (u : Circle) :
    (boundaryCircle n j.succ.succ u : ℂ) =
      holeCentre n j + ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ) := rfl

/-- The boundary circles are continuous. -/
theorem continuous_boundaryCircle (n : ℕ) (i : Fin (n + 2)) :
    Continuous (boundaryCircle n i) := by
  refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i
  · exact (continuous_const.mul continuous_subtype_val).subtype_mk _
  · exact (continuous_const.mul (continuous_subtype_val.comp (continuous_inv (G := Circle)))).subtype_mk _
  · exact (continuous_const.add
      (continuous_const.mul (continuous_subtype_val.comp (continuous_inv (G := Circle))))).subtype_mk _

/-- The boundary circles are simple. -/
theorem boundaryCircle_injective (n : ℕ) (i : Fin (n + 2)) :
    Function.Injective (boundaryCircle n i) := by
  refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i
  · intro u v h
    exact Circle.ext (mul_left_cancel₀ (by norm_num) (congrArg Subtype.val h))
  · intro u v h
    exact inv_injective (Circle.ext (mul_left_cancel₀ (by norm_num) (congrArg Subtype.val h)))
  · intro u v h
    have hj : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
    have h1 : ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    exact inv_injective (Circle.ext (mul_left_cancel₀ h1
      (add_left_cancel (congrArg Subtype.val h))))

/-- A point is on a circle of positive radius exactly when it has the right distance from the
centre. -/
theorem exists_add_real_mul_circle_iff {c z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ u : Circle, c + (ρ : ℂ) * (u : ℂ) = z) ↔ ‖z - c‖ = ρ := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  · intro h
    have h0 : z - c ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact hρ.ne h
    refine ⟨AnnulusOuterFilling.dir (z - c), ?_⟩
    rw [← h, AnnulusOuterFilling.norm_mul_coe_dir h0]
    ring

/-- The torus over the outer circle consists of the points over `|x| = 2`. -/
theorem boundaryTorus_zero (n : ℕ) :
    boundaryTorus n 0 = {x | ‖(x.1 : ℂ)‖ = 2} := by
  ext x
  constructor
  · rintro ⟨u, hu⟩
    show ‖(x.1 : ℂ)‖ = 2
    rw [← hu, coe_boundaryCircle_zero, norm_mul, Circle.norm_coe]
    simp
  · intro hx
    obtain ⟨u, hu⟩ := (exists_add_real_mul_circle_iff (c := 0) (z := (x.1 : ℂ))
      (by norm_num : (0 : ℝ) < 2)).2 (by rw [sub_zero]; exact hx)
    exact ⟨u, Subtype.ext (by rw [coe_boundaryCircle_zero, ← hu, zero_add])⟩

/-- The torus over the inner circle consists of the points over `|x| = 1/4`. -/
theorem boundaryTorus_one (n : ℕ) :
    boundaryTorus n 1 = {x | ‖(x.1 : ℂ)‖ = 1 / 4} := by
  ext x
  constructor
  · rintro ⟨u, hu⟩
    show ‖(x.1 : ℂ)‖ = 1 / 4
    rw [← hu, coe_boundaryCircle_one, norm_mul, Circle.norm_coe]
    simp
  · intro hx
    obtain ⟨u, hu⟩ := (exists_add_real_mul_circle_iff (c := 0) (z := (x.1 : ℂ))
      (by norm_num : (0 : ℝ) < 1 / 4)).2 (by rw [sub_zero]; exact hx)
    exact ⟨u⁻¹, Subtype.ext (by rw [coe_boundaryCircle_one, inv_inv, ← hu, zero_add])⟩

/-- The torus over the circle of the `j`-th hole consists of the points over that circle. -/
theorem boundaryTorus_succ_succ (n : ℕ) (j : Fin n) :
    boundaryTorus n j.succ.succ =
      {x | ‖(x.1 : ℂ) - holeCentre n j‖ = 1 / (4 * (n : ℝ))} := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
  have hρ : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
  ext x
  constructor
  · rintro ⟨u, hu⟩
    exact (exists_add_real_mul_circle_iff hρ).1
      ⟨u⁻¹, by rw [← hu, coe_boundaryCircle_succ_succ]⟩
  · intro hx
    obtain ⟨u, hu⟩ := (exists_add_real_mul_circle_iff hρ).2 hx
    exact ⟨u⁻¹, Subtype.ext (by rw [coe_boundaryCircle_succ_succ, inv_inv, ← hu])⟩

/-- Value. The boundary of `holedAnnulus n × S¹` is the union of the tori over the `n + 2`
boundary circles: no boundary circle is missing. -/
theorem boundary_eq_iUnion_boundaryTorus (n : ℕ) :
    TopManifold.boundary 3 (holedAnnulus n × Circle) = ⋃ i, boundaryTorus n i := by
  rw [boundary_holedAnnulus_prod_circle]
  ext x
  simp only [mem_iUnion, Fin.exists_fin_succ, boundaryTorus_succ_succ]
  rw [boundaryTorus_zero, show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl, boundaryTorus_one]
  rfl

/-- The tori over different boundary circles are disjoint. -/
theorem disjoint_boundaryTorus (n : ℕ) {i i' : Fin (n + 2)} (h : i ≠ i') :
    Disjoint (boundaryTorus n i) (boundaryTorus n i') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h02 : ∀ j : Fin n, x ∈ boundaryTorus n j.succ.succ →
      1 / 2 ≤ ‖(x.1 : ℂ)‖ ∧ ‖(x.1 : ℂ)‖ ≤ 1 := fun j hj => by
    rw [boundaryTorus_succ_succ] at hj
    refine norm_of_mem_closedBall_holeCentre j ?_
    rw [mem_closedBall, dist_eq_norm]
    exact le_of_eq hj
  revert h hx hx'
  refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun k => ?_) i'
  · intro h _ _; exact h rfl
  · intro _ hx hx'
    rw [boundaryTorus_zero] at hx
    rw [show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl, boundaryTorus_one] at hx'
    linarith [show ‖(x.1 : ℂ)‖ = 2 from hx, show ‖(x.1 : ℂ)‖ = 1 / 4 from hx']
  · intro _ hx hx'
    rw [boundaryTorus_zero] at hx
    linarith [show ‖(x.1 : ℂ)‖ = 2 from hx, (h02 k hx').2]
  · intro _ hx hx'
    rw [boundaryTorus_zero] at hx'
    rw [show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl, boundaryTorus_one] at hx
    linarith [show ‖(x.1 : ℂ)‖ = 1 / 4 from hx, show ‖(x.1 : ℂ)‖ = 2 from hx']
  · intro h _ _; exact h rfl
  · intro _ hx hx'
    rw [show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl, boundaryTorus_one] at hx
    linarith [show ‖(x.1 : ℂ)‖ = 1 / 4 from hx, (h02 k hx').1]
  · intro _ hx hx'
    rw [boundaryTorus_zero] at hx'
    linarith [show ‖(x.1 : ℂ)‖ = 2 from hx', (h02 j hx).2]
  · intro _ hx hx'
    rw [show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl, boundaryTorus_one] at hx'
    linarith [show ‖(x.1 : ℂ)‖ = 1 / 4 from hx', (h02 j hx).1]
  · intro h hx hx'
    rw [boundaryTorus_succ_succ] at hx hx'
    have hjk : j ≠ k := fun e => h (by rw [e])
    exact Set.disjoint_left.1 (disjoint_closedBall_holeCentre hjk)
      (by rw [mem_closedBall, dist_eq_norm]; exact le_of_eq hx)
      (by rw [mem_closedBall, dist_eq_norm]; exact le_of_eq hx')

/-- A quarter turn, the point `i` of the circle. -/
noncomputable def quarterTurn : Circle := Circle.exp (Real.pi / 2)

/-- The quarter turn is the complex number `i`. -/
theorem coe_quarterTurn : (quarterTurn : ℂ) = Complex.I := by
  rw [quarterTurn, Circle.coe_exp]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]

/-- Property (orientation as boundary). A boundary circle turns left, counterclockwise, exactly
when the whole domain lies in the disc that it bounds: the outer circle counterclockwise, the
others clockwise, so that the domain is on the left of each. -/
theorem boundaryCircle_turns_left_iff (n : ℕ) (i : Fin (n + 2)) :
    0 < ((starRingEnd ℂ) ((boundaryCircle n i quarterTurn : ℂ) - boundaryCircle n i 1) *
        ((boundaryCircle n i (-1) : ℂ) - boundaryCircle n i 1)).im ↔
      ∀ z ∈ holedAnnulus n,
        2 * ‖z - ((boundaryCircle n i 1 : ℂ) + boundaryCircle n i (-1)) / 2‖ ≤
          ‖(boundaryCircle n i 1 : ℂ) - boundaryCircle n i (-1)‖ := by
  refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i
  · simp only [coe_boundaryCircle_zero, coe_quarterTurn, Circle.coe_one, Circle.coe_neg]
    refine iff_of_true (by norm_num) fun z hz => ?_
    norm_num
    linarith [(mem_holedAnnulus.1 hz).1.2]
  · simp only [show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl, coe_boundaryCircle_one,
      Circle.coe_inv, coe_quarterTurn, Circle.coe_one, Circle.coe_neg]
    refine iff_of_false (by norm_num) fun h => ?_
    have h' := h _ (outerCircle_mem_holedAnnulus n 1)
    norm_num at h'
  · simp only [coe_boundaryCircle_succ_succ, Circle.coe_inv, coe_quarterTurn, Circle.coe_one,
      Circle.coe_neg]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos j
    set ρ : ℝ := 1 / (4 * (n : ℝ)) with hρ
    have hρ0 : 0 < ρ := by positivity
    refine iff_of_false ?_ fun h => ?_
    · rw [not_lt]
      simp
      nlinarith
    · have h' := h _ (outerCircle_mem_holedAnnulus n 1)
      have e : (holeCentre n j + (ρ : ℂ) * 1 + (holeCentre n j + (ρ : ℂ) * -1)) / 2 =
          holeCentre n j := by ring
      have e2 : holeCentre n j + (ρ : ℂ) * 1 - (holeCentre n j + (ρ : ℂ) * -1) =
          ((2 * ρ : ℝ) : ℂ) := by push_cast; ring
      rw [inv_one, inv_neg, inv_one, e, e2, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at h'
      have h2 := norm_sub_norm_le (((2 : ℝ) : ℂ) * ((1 : Circle) : ℂ)) (holeCentre n j)
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
      linarith [(norm_holeCentre_bounds n j).2, holeRadius_le n j]

/-! ### The gluing that makes the genus -/

/-- The gluing is symmetric. -/
theorem genusGluing.symm {g : ℤ} {n first : ℕ} {x y : holedAnnulus n × Circle}
    (h : genusGluing g first x y) : genusGluing g first y x := by
  obtain ⟨i, i', u, t, rfl, h⟩ := h
  by_cases hg : 0 ≤ g
  · rw [if_pos hg] at h
    obtain ⟨⟨j, hj⟩, rfl⟩ := h
    refine ⟨i', i, u⁻¹, t, rfl, ?_⟩
    rw [if_pos hg, inv_inv]
    exact ⟨⟨j, hj.symm.imp (fun e => ⟨e.2, e.1⟩) (fun e => ⟨e.2, e.1⟩)⟩, rfl⟩
  · rw [if_neg hg] at h
    obtain ⟨hfirst, rfl, rfl⟩ := h
    refine ⟨i', i', -u, t⁻¹, rfl, ?_⟩
    rw [if_neg hg, neg_neg, inv_inv]
    exact ⟨hfirst, rfl, rfl⟩

/-- A point determines its boundary circle and its parameter. -/
theorem boundaryCircle_inj {n : ℕ} {i i' : Fin (n + 2)} {u u' : Circle}
    (h : boundaryCircle n i u = boundaryCircle n i' u') : i = i' ∧ u = u' := by
  have hi : i = i' := by
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_boundaryTorus n hne)
      (show (boundaryCircle n i u, (1 : Circle)) ∈ boundaryTorus n i from ⟨u, rfl⟩) ⟨u', h.symm⟩
  subst hi
  exact ⟨rfl, boundaryCircle_injective n i h⟩

/-- Property. The gluing is free: no point is glued to itself, so that the quotient has no
branching and is again a manifold along the glued tori. -/
theorem not_genusGluing_self {g : ℤ} {n first : ℕ} (x : holedAnnulus n × Circle) :
    ¬ genusGluing g first x x := by
  rintro ⟨i, i', u, t, rfl, h⟩
  by_cases hg : 0 ≤ g
  · rw [if_pos hg] at h
    obtain ⟨⟨j, hj⟩, he⟩ := h
    have := congrArg Fin.val (boundaryCircle_inj (congrArg Prod.fst he)).1
    omega
  · rw [if_neg hg] at h
    obtain ⟨-, -, he⟩ := h
    exact Circle.neg_ne_self u (boundaryCircle_inj (congrArg Prod.fst he)).2.symm

/-- The gluing is a pairing: a point is glued to at most one other point. -/
theorem genusGluing.unique {g : ℤ} {n first : ℕ} {x y y' : holedAnnulus n × Circle}
    (h : genusGluing g first x y) (h' : genusGluing g first x y') : y = y' := by
  obtain ⟨i, k, u, t, rfl, h⟩ := h
  obtain ⟨i', k', u', t', he, h'⟩ := h'
  obtain ⟨hie, rfl⟩ := boundaryCircle_inj (congrArg Prod.fst he)
  subst hie
  obtain rfl : t = t' := congrArg Prod.snd he
  by_cases hg : 0 ≤ g
  · rw [if_pos hg] at h h'
    obtain ⟨⟨j, hj⟩, rfl⟩ := h
    obtain ⟨⟨j', hj'⟩, rfl⟩ := h'
    rw [show k = k' from Fin.ext (by omega)]
  · rw [if_neg hg] at h h'
    rw [h.2.2, h'.2.2]

/-- Property. For `b` free boundary tori the gluing uses exactly the tori over the last
`genusHoles g` boundary circles, `2g` for handles and `|g|` for crosscaps, and pairs off each
of their points: no genus torus stays in the boundary. -/
theorem exists_genusGluing_iff (g : ℤ) (m : ℕ) {n : ℕ} (hn : n + 2 = m + genusHoles g)
    (x : holedAnnulus n × Circle) :
    (∃ y, genusGluing g m x y) ↔ ∃ i : Fin (n + 2), m ≤ (i : ℕ) ∧ x ∈ boundaryTorus n i := by
  constructor
  · rintro ⟨y, i, i', u, t, rfl, h⟩
    refine ⟨i, ?_, u, rfl⟩
    by_cases hg : 0 ≤ g
    · rw [if_pos hg] at h
      obtain ⟨⟨j, hj⟩, -⟩ := h
      omega
    · rw [if_neg hg] at h
      exact h.1
  · rintro ⟨i, hi, u, hu⟩
    by_cases hg : 0 ≤ g
    · have hh : n + 2 = m + 2 * g.natAbs := by rwa [genusHoles, if_pos hg] at hn
      have hi2 := i.isLt
      rcases Nat.even_or_odd ((i : ℕ) - m) with ⟨j, hj⟩ | ⟨j, hj⟩
      · refine ⟨(boundaryCircle n ⟨i + 1, by omega⟩ u⁻¹, x.2), i, ⟨i + 1, by omega⟩, u, x.2,
          Prod.ext hu.symm rfl, ?_⟩
        rw [if_pos hg]
        refine ⟨⟨j, Or.inl ⟨by omega, ?_⟩⟩, rfl⟩
        show (i : ℕ) + 1 = m + 2 * j + 1
        omega
      · refine ⟨(boundaryCircle n ⟨i - 1, by omega⟩ u⁻¹, x.2), i, ⟨i - 1, by omega⟩, u, x.2,
          Prod.ext hu.symm rfl, ?_⟩
        rw [if_pos hg]
        refine ⟨⟨j, Or.inr ⟨by omega, ?_⟩⟩, rfl⟩
        show (i : ℕ) - 1 = m + 2 * j
        omega
    · refine ⟨(boundaryCircle n i (-u), x.2⁻¹), i, i, u, x.2, Prod.ext hu.symm rfl, ?_⟩
      rw [if_neg hg]
      exact ⟨hi, rfl, rfl⟩

/-- Property. Going from one point of a glued torus to another, the gluing multiplies the
increments in the two angles by signs `d` and `e` with `d e = -1`: it reverses the orientation of
the torus, so that the total space is orientable, over crosscaps too. -/
theorem genusGluing_orientation_reversing {g : ℤ} {n first : ℕ} {i i' k k' : Fin (n + 2)}
    {u t v s u' t' v' s' : Circle}
    (h : genusGluing g first (boundaryCircle n i u, t) (boundaryCircle n i' v, s))
    (h' : genusGluing g first (boundaryCircle n k u', t') (boundaryCircle n k' v', s')) :
    ∃ d e : ℤ, d * e = -1 ∧ v' / v = (u' / u) ^ d ∧ s' / s = (t' / t) ^ e := by
  obtain ⟨a, a', x, z, he, h⟩ := h
  obtain ⟨c, c', x', z', he', h'⟩ := h'
  obtain ⟨-, rfl⟩ := boundaryCircle_inj (congrArg Prod.fst he)
  obtain ⟨-, rfl⟩ := boundaryCircle_inj (congrArg Prod.fst he')
  obtain rfl : t = z := congrArg Prod.snd he
  obtain rfl : t' = z' := congrArg Prod.snd he'
  by_cases hg : 0 ≤ g
  · rw [if_pos hg] at h h'
    obtain ⟨-, h⟩ := h
    obtain ⟨-, h'⟩ := h'
    refine ⟨-1, 1, by norm_num, ?_, ?_⟩
    · rw [(boundaryCircle_inj (congrArg Prod.fst h)).2,
        (boundaryCircle_inj (congrArg Prod.fst h')).2, zpow_neg_one, inv_div, inv_div_inv]
    · rw [show s = t from congrArg Prod.snd h, show s' = t' from congrArg Prod.snd h', zpow_one]
  · rw [if_neg hg] at h h'
    refine ⟨1, -1, by norm_num, ?_, ?_⟩
    · rw [(boundaryCircle_inj (congrArg Prod.fst h.2.2)).2,
        (boundaryCircle_inj (congrArg Prod.fst h'.2.2)).2, zpow_one, neg_div_neg_eq]
    · rw [show s = t⁻¹ from congrArg Prod.snd h.2.2, show s' = t'⁻¹ from congrArg Prod.snd h'.2.2,
        zpow_neg_one, inv_div, inv_div_inv]

/-- Property (non-orientable base). Over a surface with `g < 0` the gluing reverses the fibres
and preserves the boundary direction of the base circles, as crosscaps do; over one with
`g ≥ 0` it keeps the fibres and reverses the base circles, as handles do. -/
theorem genusGluing.snd_eq {g : ℤ} {n first : ℕ} {x y : holedAnnulus n × Circle}
    (h : genusGluing g first x y) : (0 ≤ g → y.2 = x.2) ∧ (g < 0 → y.2 = x.2⁻¹) := by
  obtain ⟨i, i', u, t, rfl, h⟩ := h
  by_cases hg : 0 ≤ g
  · rw [if_pos hg] at h
    exact ⟨fun _ => by rw [h.2], fun hlt => absurd hlt (not_lt.2 hg)⟩
  · rw [if_neg hg] at h
    exact ⟨fun hle => absurd hle hg, fun _ => by rw [h.2.2]⟩

/-- Property. A handle glues two different boundary circles. -/
theorem genusGluing_handle_ne {g : ℤ} {n first : ℕ} {i i' : Fin (n + 2)} {u v t s : Circle}
    (hg : 0 ≤ g)
    (h : genusGluing g first (boundaryCircle n i u, t) (boundaryCircle n i' v, s)) : i ≠ i' := by
  obtain ⟨k, k', x, z, he, h⟩ := h
  rw [if_pos hg] at h
  obtain ⟨⟨j, hj⟩, hv⟩ := h
  obtain ⟨rfl, -⟩ := boundaryCircle_inj (congrArg Prod.fst he)
  obtain ⟨rfl, -⟩ := boundaryCircle_inj (congrArg Prod.fst hv)
  exact fun e => by
    subst e
    omega

/-- Value (Euler characteristic of the base). A sphere with the genus circles used up has the
Euler characteristic of the closed surface, `2 - genusHoles g`: `-2` for the double torus, `-1` for
three crosscaps, `2` for the sphere. -/
theorem two_sub_genusHoles_values : (2 : ℤ) - genusHoles 2 = -2 ∧ (2 : ℤ) - genusHoles (-3) = -1 ∧
    (2 : ℤ) - genusHoles 0 = 2 := by
  decide

/-! ### Existence, uniqueness, first properties -/

/-- The numerator and the denominator of a rational number are coprime. -/
theorem exists_den_mul_add_num_mul_eq_one (r : ℚ) : ∃ a b : ℤ, a * (r.den : ℤ) + b * r.num = 1 := by
  obtain ⟨b, a, h⟩ : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  exact ⟨a, b, by linarith⟩

/-- The unimodular change of coordinates of the torus that carries the circle `u ↦ (u, 1)` to the
curve `u ↦ (u ^ β, u ^ α)`, for a rational number `α/β`. -/
theorem exists_torus_homeomorph_slope (r : ℚ) : ∃ ψ : Circle × Circle → Circle × Circle,
    Continuous ψ ∧ Function.Bijective ψ ∧ ∀ u : Circle, ψ (u, 1) = (u ^ r.den, u ^ r.num) := by
  obtain ⟨a, b, hab⟩ := exists_den_mul_add_num_mul_eq_one r
  refine ⟨fun x => (x.1 ^ (r.den : ℤ) * x.2 ^ (-b), x.1 ^ r.num * x.2 ^ a),
    ((continuous_fst.zpow _).mul (continuous_snd.zpow _)).prodMk
      ((continuous_fst.zpow _).mul (continuous_snd.zpow _)), ⟨?_, ?_⟩, fun u => ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    have h1 : x ^ (r.den : ℤ) * y ^ (-b) = x' ^ (r.den : ℤ) * y' ^ (-b) := congrArg Prod.fst hxy
    have h2 : x ^ r.num * y ^ a = x' ^ r.num * y' ^ a := congrArg Prod.snd hxy
    have hx : x = x' := by
      rw [← Torus.unimodular_inv_fst hab x y, h1, h2, Torus.unimodular_inv_fst hab]
    have hy : y = y' := by
      rw [← Torus.unimodular_inv_snd hab x y, h1, h2, Torus.unimodular_inv_snd hab]
    rw [hx, hy]
  · rintro ⟨z, v⟩
    exact ⟨(z ^ a * v ^ b, z ^ (-r.num) * v ^ (r.den : ℤ)),
      Prod.ext (Torus.unimodular_fst hab z v) (Torus.unimodular_snd hab z v)⟩
  · show (u ^ (r.den : ℤ) * 1 ^ (-b), u ^ r.num * 1 ^ a) = _
    rw [one_zpow, one_zpow, mul_one, mul_one, zpow_natCast]

/-- The planar piece can be filled along any of its first boundary tori with any slopes. -/
theorem exists_planarFilling {n m : ℕ} (h : m ≤ n + 2) (r : Fin m → ℚ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (j : holedAnnulus n × Circle → Y),
      IsDehnFillingVia j (fun i : Fin m => boundaryTorus n (i.castLE h))
          (fun i => slopeCurve (boundaryCircle n (i.castLE h)) (r i)) ∧
        IsDehnFilling (holedAnnulus n × Circle) (fun i : Fin m => boundaryTorus n (i.castLE h))
          (fun i => slopeCurve (boundaryCircle n (i.castLE h)) (r i)) Y := by
  choose ψ hψc hψb hψ using fun i => exists_torus_homeomorph_slope (r i)
  let φ : Fin m → Circle × Circle → holedAnnulus n × Circle := fun i x =>
    (boundaryCircle n (i.castLE h) (ψ i x).1, (ψ i x).2)
  have hr : ∀ i, range (φ i) = boundaryTorus n (i.castLE h) := by
    intro i
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨u, hu⟩
      obtain ⟨y, hy⟩ := (hψb i).surjective (u, x.2)
      exact ⟨y, Prod.ext (by show boundaryCircle n (i.castLE h) (ψ i y).1 = x.1; rw [hy, hu])
        (by show (ψ i y).2 = x.2; rw [hy])⟩
  have hφ : ∀ i, IsClosedEmbedding (φ i) := fun i =>
    (((continuous_boundaryCircle n _).comp (continuous_fst.comp (hψc i))).prodMk
      (continuous_snd.comp (hψc i))).isClosedEmbedding fun x y hxy => (hψb i).injective
        (Prod.ext (boundaryCircle_injective n (i.castLE h) (congrArg Prod.fst hxy :))
          (congrArg Prod.snd hxy :))
  have hdisj : ∀ i k, i ≠ k → Disjoint (range (φ i)) (range (φ k)) := fun i k hik => by
    rw [hr, hr]
    exact disjoint_boundaryTorus n fun e => hik (Fin.castLE_injective h e)
  obtain ⟨Y, tY, j, g, hg⟩ := exists_isDehnFillingGluing φ hφ hdisj
  have hT : (fun i => range (φ i)) = fun i : Fin m => boundaryTorus n (i.castLE h) := funext hr
  have hc : (fun i u => φ i (u, 1)) =
      fun i => slopeCurve (boundaryCircle n (i.castLE h)) (r i) := by
    funext i u
    show (boundaryCircle n _ (ψ i (u, 1)).1, (ψ i (u, 1)).2) = _
    rw [hψ i u]
    rfl
  rw [hT, hc] at hg
  refine ⟨Y, tY, j, ⟨g, hg⟩, hg.isDehnFilling_of_subset_boundary
    (isTopologicalManifold_holedAnnulus_prod_circle n) fun i => ?_⟩
  rw [boundary_eq_iUnion_boundaryTorus]
  exact subset_iUnion _ _

/-- Property (existence). For every genus, positive, zero or negative, every number of boundary
tori and every list of slopes there is a space that is `M(g, b; r)`. -/
theorem exists_isSeifertManifold (g : ℤ) (b : ℕ) (r : List ℚ) :
    ∃ (X : Type) (_ : TopologicalSpace X), IsSeifertManifold g b r X := by
  obtain ⟨Y, tY, j, hj, -⟩ := exists_planarFilling
    (n := b + (r.length - 2) + genusHoles g) (m := (r.length - 2) + 2) (by omega)
    (fun i => r.getD i 0)
  have hinj : Function.Injective j := by
    obtain ⟨_, hg⟩ := hj
    exact hg.1.injective
  let S : Setoid Y :=
    { r := fun y y' => y = y' ∨
        ∃ x x', genusGluing g ((r.length - 2) + 2 + b) x x' ∧ y = j x ∧ y' = j x'
      iseqv :=
        { refl := fun y => Or.inl rfl
          symm := by
            rintro y y' (rfl | ⟨x, x', hx, h1, h2⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨x', x, hx.symm, h2, h1⟩
          trans := by
            rintro y y' y'' (rfl | ⟨x, x', hx, h1, h2⟩) (rfl | ⟨z, z', hz, h3, h4⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨z, z', hz, h3, h4⟩
            · exact Or.inr ⟨x, x', hx, h1, h2⟩
            · have e : x' = z := hinj (h2.symm.trans h3)
              subst e
              exact Or.inl (by rw [h1, h4, hx.symm.unique hz]) } }
  exact ⟨Quotient S, inferInstance, Y, tY, j, Quotient.mk S, hj, isQuotientMap_quotient_mk',
    fun y y' => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩⟩

/-- Property (uniqueness). The data determine the space up to homeomorphism: if `X` is the
manifold `M(g, b; r)`, then the spaces that satisfy the relation for the same data are exactly
the spaces homeomorphic to `X`. -/
theorem IsSeifertManifold.iff_nonempty_homeomorph {g : ℤ} {b : ℕ} {r : List ℚ} {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (h : IsSeifertManifold g b r X) :
    IsSeifertManifold g b r Z ↔ Nonempty (X ≃ₜ Z) := by
  obtain ⟨Y, tY, j, f, hj, hf, hker⟩ := h
  constructor
  · rintro ⟨Y', tY', j', f', hj', hf', hker'⟩
    obtain ⟨e, he⟩ := hj.exists_homeomorph hj'
    have hq : IsQuotientMap (f' ∘ e) := hf'.comp e.isQuotientMap
    refine ⟨hf.homeomorphOfKerEq hq fun y y' => ?_⟩
    show f y = f y' ↔ f' (e y) = f' (e y')
    rw [hker, hker']
    simp only [e.injective.eq_iff, ← he]
  · rintro ⟨e⟩
    refine ⟨Y, tY, j, e ∘ f, hj, e.isQuotientMap.comp hf, fun y y' => ?_⟩
    simp only [Function.comp_apply, e.injective.eq_iff]
    exact hker y y'

/-- Property. The manifold `M(g, b; r)` is compact. -/
theorem IsSeifertManifold.compactSpace {g : ℤ} {b : ℕ} {r : List ℚ} {X : Type*}
    [TopologicalSpace X] (h : IsSeifertManifold g b r X) : CompactSpace X := by
  obtain ⟨Y, _, j, f, ⟨_, hj, hg, -, hcov, -, -, -⟩, hf, -⟩ := h
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : CompactSpace Y := by
    refine ⟨?_⟩
    rw [← hcov]
    exact (isCompact_range hj.continuous).union
      (isCompact_iUnion fun i => isCompact_range (hg i).continuous)
  exact hf.surjective.compactSpace hf.continuous

/-- The glued pairs form a closed set. -/
theorem isClosed_genusGluing (g : ℤ) (n first : ℕ) :
    IsClosed {p : (holedAnnulus n × Circle) × (holedAnnulus n × Circle) |
      genusGluing g first p.1 p.2} := by
  let F : Fin (n + 2) → Fin (n + 2) → Circle × Circle →
      (holedAnnulus n × Circle) × (holedAnnulus n × Circle) := fun i i' x =>
    if 0 ≤ g then ((boundaryCircle n i x.1, x.2), (boundaryCircle n i' x.1⁻¹, x.2))
    else ((boundaryCircle n i x.1, x.2), (boundaryCircle n i (-x.1), x.2⁻¹))
  let P : Fin (n + 2) → Fin (n + 2) → Prop := fun i i' =>
    if 0 ≤ g then ∃ j : ℕ, ((i : ℕ) = first + 2 * j ∧ (i' : ℕ) = first + 2 * j + 1) ∨
      ((i : ℕ) = first + 2 * j + 1 ∧ (i' : ℕ) = first + 2 * j)
    else first ≤ (i : ℕ) ∧ i' = i
  have he : {p : (holedAnnulus n × Circle) × (holedAnnulus n × Circle) |
      genusGluing g first p.1 p.2} = ⋃ q : {q : Fin (n + 2) × Fin (n + 2) // P q.1 q.2},
        range (F q.1.1 q.1.2) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_range, genusGluing, P, F]
    by_cases hg : 0 ≤ g
    · simp only [if_pos hg]
      constructor
      · rintro ⟨i, i', u, t, rfl, hP, rfl⟩
        exact ⟨⟨(i, i'), (if_pos hg).symm ▸ hP⟩, (u, t), rfl⟩
      · rintro ⟨⟨⟨i, i'⟩, hP⟩, ⟨u, t⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨i, i', u, t, rfl, by rwa [if_pos hg] at hP, rfl⟩
    · simp only [if_neg hg]
      constructor
      · rintro ⟨i, i', u, t, rfl, hfirst, rfl, rfl⟩
        exact ⟨⟨(i', i'), by rw [if_neg hg]; exact ⟨hfirst, rfl⟩⟩, (u, t), rfl⟩
      · rintro ⟨⟨⟨i, i'⟩, hP⟩, ⟨u, t⟩, h⟩
        rw [if_neg hg] at hP
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨i, i', u, t, rfl, hP.1, hP.2, rfl⟩
  rw [he]
  refine isClosed_iUnion_of_finite fun q => IsCompact.isClosed (isCompact_range ?_)
  have hc := continuous_boundaryCircle n
  by_cases hg : 0 ≤ g
  · simp only [F, if_pos hg]
    exact (((hc _).comp continuous_fst).prodMk continuous_snd).prodMk
      (((hc _).comp continuous_fst.inv).prodMk continuous_snd)
  · simp only [F, if_neg hg]
    exact (((hc _).comp continuous_fst).prodMk continuous_snd).prodMk
      (((hc _).comp continuous_fst.neg).prodMk continuous_snd.inv)

/-- Property. The manifold `M(g, b; r)` is a Hausdorff space: no space that is not Hausdorff
satisfies the relation. -/
theorem IsSeifertManifold.t2Space {g : ℤ} {b : ℕ} {r : List ℚ} {X : Type*}
    [TopologicalSpace X] (h : IsSeifertManifold g b r X) : T2Space X := by
  obtain ⟨Y, _, j, f, hjv, hf, hker⟩ := h
  obtain ⟨g', hg'⟩ := hjv
  have : T2Space Y := hg'.t2Space
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : CompactSpace Y := by
    refine ⟨?_⟩
    rw [← hg'.2.2.2.1]
    exact (isCompact_range hg'.1.continuous).union
      (isCompact_iUnion fun i => isCompact_range (hg'.2.1 i).continuous)
  refine hf.t2Space_of_isClosed_ker ?_
  have he : {p : Y × Y | f p.1 = f p.2} = diagonal Y ∪ Prod.map j j ''
      {p | genusGluing g ((r.length - 2) + 2 + b) p.1 p.2} := by
    ext ⟨y, y'⟩
    simp only [mem_ofPred_eq, hker, mem_union, mem_diagonal_iff, mem_image]
    exact or_congr_right ⟨fun ⟨x, x', h1, h2, h3⟩ => ⟨(x, x'), h1, by rw [h2, h3]; rfl⟩,
      fun ⟨p, h1, h2⟩ =>
        ⟨p.1, p.2, h1, (congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩⟩
  rw [he]
  exact isClosed_diagonal.union
    ((hg'.1.prodMap hg'.1).isClosedMap _ (isClosed_genusGluing _ _ _))

/-- Property. The manifold `M(g, b; r)` is not empty. -/
theorem IsSeifertManifold.nonempty {g : ℤ} {b : ℕ} {r : List ℚ} {X : Type*}
    [TopologicalSpace X] (h : IsSeifertManifold g b r X) : Nonempty X := by
  obtain ⟨Y, _, j, f, -⟩ := h
  exact ⟨f (j (boundaryCircle _ 0 1, 1))⟩

/-! ### Genus zero -/

/-- Value (the planar case). For `g = 0` nothing is glued: `M(0, b; r)` is the Dehn filling of
the product of a sphere with holes and the circle along the first boundary tori with the
slopes of the list. -/
theorem isSeifertManifold_genus_zero_iff (b : ℕ) (r : List ℚ) (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 b r X ↔
      IsDehnFilling (holedAnnulus (b + (r.length - 2) + genusHoles 0) × Circle)
        (fun i : Fin ((r.length - 2) + 2) =>
          boundaryTorus (b + (r.length - 2) + genusHoles 0) (i.castLE (by omega)))
        (fun i => slopeCurve
          (boundaryCircle (b + (r.length - 2) + genusHoles 0) (i.castLE (by omega)))
          (r.getD i 0)) X := by
  have h0 : genusHoles 0 = 0 := rfl
  have hnone : ∀ x x' : holedAnnulus (b + (r.length - 2) + genusHoles 0) × Circle,
      ¬ genusGluing 0 ((r.length - 2) + 2 + b) x x' := by
    rintro x x' ⟨i, i', u, t, -, h⟩
    rw [if_pos le_rfl] at h
    obtain ⟨⟨k, hk⟩, -⟩ := h
    have := i.isLt
    have := i'.isLt
    omega
  constructor
  · rintro ⟨Y, tY, j, f, hj, hf, hker⟩
    have hinj : Function.Injective f := fun y y' h => by
      rcases (hker y y').1 h with h | ⟨x, x', hx, -, -⟩
      · exact h
      · exact absurd hx (hnone x x')
    obtain ⟨g, hg⟩ := hj
    let e : Y ≃ₜ X := IsHomeomorph.homeomorph f
      (isHomeomorph_iff_isQuotientMap_injective.2 ⟨hf, hinj⟩)
    refine IsDehnFilling.of_homeomorph_right e (hg.isDehnFilling_of_subset_boundary
      (isTopologicalManifold_holedAnnulus_prod_circle _) fun i => ?_)
    rw [boundary_eq_iUnion_boundaryTorus]
    exact subset_iUnion _ _
  · intro hX
    obtain ⟨Y, tY, j, hj, hY⟩ := exists_planarFilling
      (n := b + (r.length - 2) + genusHoles 0) (m := (r.length - 2) + 2) (by omega)
      (fun i => r.getD i 0)
    obtain ⟨e⟩ := hY.nonempty_homeomorph hX
    exact ⟨Y, tY, j, e, hj, e.isQuotientMap, fun y y' => e.injective.eq_iff.trans
      ⟨Or.inl, fun h => h.elim id fun ⟨x, x', hx, _⟩ => absurd hx (hnone x x')⟩⟩

/-- Value. A missing slope is the slope `0`: `M(g, b; α/β) = M(g, b; α/β, 0)` and
`M(g, b; ) = M(g, b; 0, 0)`. -/
theorem isSeifertManifold_append_zero_iff (g : ℤ) (b : ℕ) (r : ℚ) (X : Type*)
    [TopologicalSpace X] :
    (IsSeifertManifold g b [r] X ↔ IsSeifertManifold g b [r, 0] X) ∧
      (IsSeifertManifold g b [] X ↔ IsSeifertManifold g b [0, 0] X) := by
  let P : (Fin 2 → ℚ) → Prop := fun s =>
    ∃ (Y : Type) (_ : TopologicalSpace Y) (j : holedAnnulus (b + 0 + genusHoles g) × Circle → Y)
      (f : Y → X),
      IsDehnFillingVia j
          (fun i : Fin 2 => boundaryTorus (b + 0 + genusHoles g) (i.castLE (by omega)))
          (fun i => slopeCurve (boundaryCircle (b + 0 + genusHoles g) (i.castLE (by omega)))
            (s i)) ∧
        IsQuotientMap f ∧
        ∀ y y', f y = f y' ↔ y = y' ∨
          ∃ x x', genusGluing g (0 + 2 + b) x x' ∧ y = j x ∧ y' = j x'
  have e1 : (fun i : Fin 2 => [r].getD i 0) = fun i : Fin 2 => [r, 0].getD i 0 := by
    funext i
    fin_cases i <;> rfl
  have e2 : (fun i : Fin 2 => ([] : List ℚ).getD i 0) = fun i : Fin 2 => ([0, 0] : List ℚ).getD i 0 := by
    funext i
    fin_cases i <;> rfl
  constructor
  · show P (fun i => [r].getD i 0) ↔ P (fun i => [r, 0].getD i 0)
    rw [e1]
  · show P (fun i => ([] : List ℚ).getD i 0) ↔ P (fun i => [0, 0].getD i 0)
    rw [e2]

/-! ### Two slopes over the sphere with holes -/

/-- The slope `r = α/β` on the torus over the counterclockwise circle of radius `ρ` about `0` of
a subset `S` of the plane: the curve `t ↦ (ρ t ^ β, t ^ α)`. Used in the two-slope form of the
tests, where both circles run counterclockwise. -/
noncomputable def roundSlopeCurve {S : Set ℂ} (ρ : ℝ) (h : ∀ u : Circle, (ρ : ℂ) * (u : ℂ) ∈ S)
    (r : ℚ) (t : Circle) : S × Circle :=
  (⟨(ρ : ℂ) * ((t ^ r.den : Circle) : ℂ), h _⟩, t ^ r.num)

/-- The filling of `holedAnnulus b × S¹` along the tori over `|x| = 2` and `|x| = 1/4` with the
slopes `r₁` and `r₂`, both circles run counterclockwise. -/
abbrev IsPairFilling (b : ℕ) (r₁ r₂ : ℚ) (X : Type*) [TopologicalSpace X] : Prop :=
  IsDehnFilling (holedAnnulus b × Circle)
    ![{x | ‖(x.1 : ℂ)‖ = 2}, {x | ‖(x.1 : ℂ)‖ = 1 / 4}]
    ![roundSlopeCurve 2 (outerCircle_mem_holedAnnulus b) r₁,
      roundSlopeCurve (1 / 4) (innerCircle_mem_holedAnnulus b) r₂] X

/-- Value (two slopes over the sphere). `M(0, b; r₁, -r₂)` is the filling of the annulus with
holes times the circle along the slopes `r₁` and `r₂` of the two circles about `0`, both run
counterclockwise: this is the convention in which the S³ criterion reads `α₁β₂ - α₂β₁ = ±1`. -/
theorem isSeifertManifold_pair_iff (b : ℕ) (r₁ r₂ : ℚ) (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 b [r₁, -r₂] X ↔ IsPairFilling b r₁ r₂ X := by
  rw [isSeifertManifold_genus_zero_iff]
  have hT : (fun i : Fin 2 => boundaryTorus b (i.castLE (by omega))) =
      ![{x | ‖(x.1 : ℂ)‖ = 2}, {x | ‖(x.1 : ℂ)‖ = 1 / 4}] := by
    funext i
    fin_cases i
    · exact boundaryTorus_zero b
    · exact boundaryTorus_one b
  let c : Fin 2 → Circle → holedAnnulus b × Circle := fun i =>
    slopeCurve (boundaryCircle b (i.castLE (by omega))) ([r₁, -r₂].getD i 0)
  have hc0 : c 0 = roundSlopeCurve 2 (outerCircle_mem_holedAnnulus b) r₁ := rfl
  have hc1 : c 1 = fun u => roundSlopeCurve (1 / 4) (innerCircle_mem_holedAnnulus b) r₂ u⁻¹ := by
    funext u
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((1 / 4 : ℝ) : ℂ) * (((u ^ (-r₂).den)⁻¹ : Circle) : ℂ) = _
      rw [Rat.den_neg_eq_den, ← inv_pow]
      rfl
    · show u ^ (-r₂).num = (u⁻¹) ^ r₂.num
      rw [Rat.num_neg_eq_neg_num, inv_zpow, zpow_neg]
  change IsDehnFilling (holedAnnulus b × Circle)
    (fun i : Fin 2 => boundaryTorus b (i.castLE (by omega))) c X ↔ _
  rw [hT]
  constructor
  · intro h
    refine h.of_inv_curve fun i => ?_
    fin_cases i
    · exact Or.inl hc0.symm
    · refine Or.inr ?_
      show roundSlopeCurve (1 / 4) (innerCircle_mem_holedAnnulus b) r₂ = fun u => c 1 u⁻¹
      rw [hc1]
      funext u
      simp only [inv_inv]
  · intro h
    refine h.of_inv_curve fun i => ?_
    fin_cases i
    · exact Or.inl hc0
    · exact Or.inr hc1

/-- Value (two slopes over the sphere, in the orientation of the boundary): the second slope
changes sign against the counterclockwise form. -/
theorem isSeifertManifold_pair_iff' (b : ℕ) (r₁ r₂ : ℚ) (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 b [r₁, r₂] X ↔ IsPairFilling b r₁ (-r₂) X := by
  have h := isSeifertManifold_pair_iff b r₁ (-r₂) X
  rwa [neg_neg] at h


/-! In the next tests `P(b; r₁, r₂)` is the two-slope filling `IsPairFilling`, which by
`isSeifertManifold_pair_iff` is `M(0, b; r₁, -r₂)`. -/

/-- The tori over the outer circle `|x| = 2` and over the inner circle `|x| = 1/4` lie in the
boundary of the product of the annulus with holes and the circle. -/
theorem subset_boundary_holedAnnulus_prod_circle (b : ℕ) :
    {x : holedAnnulus b × Circle | ‖(x.1 : ℂ)‖ = 2} ⊆
        TopManifold.boundary 3 (holedAnnulus b × Circle) ∧
      {x : holedAnnulus b × Circle | ‖(x.1 : ℂ)‖ = 1 / 4} ⊆
        TopManifold.boundary 3 (holedAnnulus b × Circle) := by
  rw [boundary_holedAnnulus_prod_circle]
  exact ⟨fun x hx => Or.inl hx, fun x hx => Or.inr (Or.inl hx)⟩

/-! ### No boundary component -/

/-- Value. The filling `P(0; α₁/β₁, α₂/β₂)` is the Dehn filling of the solid torus `D² × S¹`
along the curve `u ↦ (u ^ (a β₁ + b α₁), u ^ (α₁ β₂ - α₂ β₁))` of its boundary torus, where
`a β₂ + b α₂ = 1`: the base is the annulus `1/4 ≤ |x| ≤ 2`, the first slope is attached along the
outer circle and the second along the inner circle. -/
theorem isPairFilling_zero_iff (r₁ r₂ : ℚ) {a b : ℤ}
    (hab : a * (r₂.den : ℤ) + b * r₂.num = 1) (X : Type*) [TopologicalSpace X] :
    IsPairFilling 0 r₁ r₂ X ↔
      IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ (a * (r₁.den : ℤ) + b * r₁.num) : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ (a * (r₁.den : ℤ) + b * r₁.num)).norm_coe.le⟩,
          u ^ (r₁.num * (r₂.den : ℤ) - r₂.num * (r₁.den : ℤ)))) X := by
  refine AnnulusFilling.isDehnFilling_iff_solidTorus
    ((Homeomorph.setCongr holedAnnulus_zero).prodCongr (Homeomorph.refl Circle)) hab
    rfl rfl (fun t => ⟨?_, rfl⟩) (fun t => ⟨?_, rfl⟩)
  · show ((2 : ℝ) : ℂ) * ((t ^ r₁.den : Circle) : ℂ) = _
    rw [zpow_natCast]
    norm_num
  · show ((1 / 4 : ℝ) : ℂ) * ((t ^ r₂.den : Circle) : ℂ) = _
    rw [zpow_natCast]
    norm_num

/-- Value. `P(0; α₁/β₁, α₂/β₂)` is the three-sphere exactly when `α₁ β₂ - α₂ β₁ = ± 1`. -/
theorem isPairFilling_zero_sphere_iff (r₁ r₂ : ℚ) :
    IsPairFilling 0 r₁ r₂ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      r₁.num * r₂.den - r₂.num * r₁.den = 1 ∨ r₁.num * r₂.den - r₂.num * r₁.den = -1 := by
  obtain ⟨a, b, hab⟩ := exists_den_mul_add_num_mul_eq_one r₂
  rw [isPairFilling_zero_iff r₁ r₂ hab]
  exact Surgery.Unknot.isDehnFilling_solidTorus_sphere_iff _ _

/-- Value. The fundamental group of `P(0; α₁/β₁, α₂/β₂)` is cyclic of order
`|α₁ β₂ - α₂ β₁|`, and infinite cyclic if this number is zero. -/
theorem IsPairFilling.nonempty_fundamentalGroup_mulEquiv {r₁ r₂ : ℚ} {X : Type*}
    [TopologicalSpace X] (h : IsPairFilling 0 r₁ r₂ X) (x : X) :
    Nonempty (FundamentalGroup X x ≃*
      Multiplicative (ZMod (r₁.num * r₂.den - r₂.num * r₁.den).natAbs)) := by
  obtain ⟨a, b, hab⟩ := exists_den_mul_add_num_mul_eq_one r₂
  exact (Surgery.Unknot.pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling
    ((isPairFilling_zero_iff r₁ r₂ hab X).1 h)).2 x

/-- Example. The three-sphere is `P(0; 1/2, 1/3)`: here `α₁ β₂ - α₂ β₁ = 3 - 2 = 1`. -/
theorem isPairFilling_zero_half_third_sphere :
    IsPairFilling 0 (1 / 2) (1 / 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isPairFilling_zero_sphere_iff]
  have h1 : (1 / 2 : ℚ).num = 1 := by norm_num
  have h2 : (1 / 2 : ℚ).den = 2 := by norm_num
  have h3 : (1 / 3 : ℚ).num = 1 := by norm_num
  have h4 : (1 / 3 : ℚ).den = 3 := by norm_num
  rw [h1, h2, h3, h4]
  norm_num

/-- Non-example. The three-sphere is not `P(0; 1/2, -1/3)`: here
`α₁ β₂ - α₂ β₁ = 3 + 2 = 5`. The sign of one slope matters against the other. -/
theorem not_isPairFilling_zero_half_neg_third_sphere :
    ¬ IsPairFilling 0 (1 / 2) (-1 / 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isPairFilling_zero_sphere_iff]
  have h1 : (1 / 2 : ℚ).num = 1 := by norm_num
  have h2 : (1 / 2 : ℚ).den = 2 := by norm_num
  have h3 : (-1 / 3 : ℚ).num = -1 := by norm_num
  have h4 : (-1 / 3 : ℚ).den = 3 := by norm_num
  rw [h1, h2, h3, h4]
  norm_num

/-- Value. If `p = α₁ β₂ - α₂ β₁ ≥ 1` and `a β₂ + b α₂ = 1`, then `P(0; α₁/β₁, α₂/β₂)` is the
lens space `L(p, a β₁ + b α₁)`. -/
theorem isPairFilling_zero_lensSpace_iff (r₁ r₂ : ℚ) {a b : ℤ}
    (hab : a * (r₂.den : ℤ) + b * r₂.num = 1) (p : ℕ) (hp : 0 < p)
    (h : r₁.num * (r₂.den : ℤ) - r₂.num * (r₁.den : ℤ) = p) (X : Type*) [TopologicalSpace X] :
    IsPairFilling 0 r₁ r₂ X ↔
      Nonempty (LensSpace p (a * (r₁.den : ℤ) + b * r₁.num) ≃ₜ X) := by
  obtain ⟨x, y, hxy⟩ := exists_den_mul_add_num_mul_eq_one r₁
  have hco : IsCoprime (p : ℤ) (a * (r₁.den : ℤ) + b * r₁.num) :=
    ⟨y * a - x * b, x * (r₂.den : ℤ) + y * r₂.num, by
      rw [← h]
      linear_combination hxy + (x * (r₁.den : ℤ) + y * r₁.num) * hab⟩
  rw [isPairFilling_zero_iff r₁ r₂ hab, h]
  exact Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff p hp _ hco

/-! ### No boundary component and at most one singular fibre -/

/-- Value. The filling `P(0; α/β)`, that is `P(0; α/β, 0)`, is the Dehn filling of the
solid torus `D² × S¹` along the curve `u ↦ (u ^ β, u ^ α)` of its boundary torus: the slope `0`
closes the hole of the annulus again. -/
theorem isPairFilling_zero_right_zero_iff (r : ℚ) (X : Type*) [TopologicalSpace X] :
    IsPairFilling 0 r 0 X ↔
      IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ (r.den : ℤ) : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ (r.den : ℤ)).norm_coe.le⟩, u ^ r.num)) X := by
  have hab : (1 : ℤ) * (((0 : ℚ).den : ℕ) : ℤ) + 0 * (0 : ℚ).num = 1 := by norm_num
  rw [isPairFilling_zero_iff r 0 hab]
  have e1 : (1 : ℤ) * (r.den : ℤ) + 0 * r.num = r.den := by ring
  have e2 : r.num * (((0 : ℚ).den : ℕ) : ℤ) - (0 : ℚ).num * (r.den : ℤ) = r.num := by norm_num
  simp only [e1, e2]

/-- Value. `P(0; α/β)` is the three-sphere exactly when `α = ± 1`. -/
theorem isPairFilling_zero_right_zero_sphere_iff (r : ℚ) :
    IsPairFilling 0 r 0 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      r.num = 1 ∨ r.num = -1 := by
  rw [isPairFilling_zero_right_zero_iff]
  exact Surgery.Unknot.isDehnFilling_solidTorus_sphere_iff r.den r.num

/-- Value. For coprime `p ≥ 1` and `a ≥ 1`, the manifold `P(0; p/a)` is the lens space
`L(p, a)`. -/
theorem isPairFilling_zero_right_zero_lensSpace_iff (p a : ℕ) (hp : 0 < p) (ha : 0 < a)
    (hpa : Nat.Coprime p a) (X : Type*) [TopologicalSpace X] :
    IsPairFilling 0 ((p : ℚ) / a) 0 X ↔ Nonempty (LensSpace p a ≃ₜ X) := by
  have hden : ((((p : ℚ) / a).den : ℕ) : ℤ) = a := by
    have h := Rat.den_div_eq_of_coprime (a := (p : ℤ)) (b := (a : ℤ)) (by exact_mod_cast ha)
      (by simpa using hpa)
    rw [Int.cast_natCast, Int.cast_natCast] at h
    exact h
  have hnum : ((p : ℚ) / a).num = p := by
    have h := Rat.num_div_eq_of_coprime (a := (p : ℤ)) (b := (a : ℤ)) (by exact_mod_cast ha)
      (by simpa using hpa)
    rw [Int.cast_natCast, Int.cast_natCast] at h
    exact h
  rw [isPairFilling_zero_right_zero_iff]
  simp only [hden, hnum]
  exact Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff p hp a
    (by exact_mod_cast Nat.isCoprime_iff_coprime.2 hpa)

/-- Value. `P(0; )`, that is `P(0; 0, 0)`, is `S² × S¹`: the spaces that satisfy the
relation are the spaces homeomorphic to the product of the two-sphere and the circle. -/
theorem isPairFilling_zero_zero_zero_iff (X : Type*) [TopologicalSpace X] :
    IsPairFilling 0 0 0 X ↔
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle ≃ₜ X) := by
  rw [isPairFilling_zero_right_zero_iff]
  have hc : (fun (_ : Fin 1) (u : Circle) =>
      ((⟨((u ^ (((0 : ℚ).den : ℕ) : ℤ) : Circle) : ℂ),
        mem_closedBall_zero_iff.2 (u ^ (((0 : ℚ).den : ℕ) : ℤ)).norm_coe.le⟩,
        u ^ (0 : ℚ).num) : closedBall (0 : ℂ) 1 × Circle)) = fun _ => solidTorusMeridian := by
    funext _ u
    simp [solidTorusMeridian]
  rw [hc]
  exact ⟨fun h => Surgery.Unknot.isDehnFilling_solidTorus_sphere_prod_circle.nonempty_homeomorph h,
    fun ⟨e⟩ => Surgery.Unknot.isDehnFilling_solidTorus_sphere_prod_circle.of_homeomorph_right e⟩

/-- Non-example. The three-sphere is not `P(0; 2/3)`. -/
theorem not_isPairFilling_zero_two_thirds_sphere :
    ¬ IsPairFilling 0 (2 / 3) 0 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isPairFilling_zero_right_zero_sphere_iff]
  have h : (2 / 3 : ℚ).num = 2 := by norm_num
  rw [h]
  omega

/-- Non-example. The three-sphere is not `P(0; )`, which is `S² × S¹`. -/
theorem not_isPairFilling_zero_zero_zero_sphere :
    ¬ IsPairFilling 0 0 0 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isPairFilling_zero_right_zero_sphere_iff, Rat.num_zero]
  omega

/-- Property. The tori over the outer circle and over the inner circle, along which the solid
tori are attached, are components of the boundary of the product of the annulus with holes and
the circle. -/
theorem exists_eq_connectedComponentIn_boundary (b : ℕ) :
    (∃ x ∈ TopManifold.boundary 3 (holedAnnulus b × Circle),
      {x : holedAnnulus b × Circle | ‖(x.1 : ℂ)‖ = 2} =
        connectedComponentIn (TopManifold.boundary 3 (holedAnnulus b × Circle)) x) ∧
      ∃ x ∈ TopManifold.boundary 3 (holedAnnulus b × Circle),
        {x : holedAnnulus b × Circle | ‖(x.1 : ℂ)‖ = 1 / 4} =
          connectedComponentIn (TopManifold.boundary 3 (holedAnnulus b × Circle)) x := by
  obtain ⟨X, _, h⟩ := exists_isSeifertManifold 0 b [0, -0]
  replace h := (isSeifertManifold_pair_iff b 0 0 X).1 h
  exact ⟨h.exists_eq_component 0, h.exists_eq_component 1⟩

/-! ### Mirror image -/

/-- Reversing the direction of the fibres changes the sign of both slopes. -/
theorem IsPairFilling.neg {b : ℕ} {r₁ r₂ : ℚ} {X : Type*} [TopologicalSpace X]
    (h : IsPairFilling b r₁ r₂ X) : IsPairFilling b (-r₁) (-r₂) X := by
  have h' := IsDehnFilling.of_homeomorph
    ((Homeomorph.refl (holedAnnulus b)).prodCongr (Homeomorph.inv Circle)) h
  have hT : (fun i : Fin 2 =>
      ((Homeomorph.refl (holedAnnulus b)).prodCongr (Homeomorph.inv Circle)) ''
        (![{x : holedAnnulus b × Circle | ‖(x.1 : ℂ)‖ = 2},
          {x | ‖(x.1 : ℂ)‖ = 1 / 4}] i)) =
      ![{x : holedAnnulus b × Circle | ‖(x.1 : ℂ)‖ = 2},
        {x | ‖(x.1 : ℂ)‖ = 1 / 4}] := by
    funext i
    fin_cases i
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨(x.1, x.2⁻¹), hx, Prod.ext rfl (inv_inv x.2)⟩
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨(x.1, x.2⁻¹), hx, Prod.ext rfl (inv_inv x.2)⟩
  have hc : (fun (i : Fin 2) (u : Circle) =>
      ((Homeomorph.refl (holedAnnulus b)).prodCongr (Homeomorph.inv Circle))
        ((![roundSlopeCurve 2 (outerCircle_mem_holedAnnulus b) r₁,
          roundSlopeCurve (1 / 4) (innerCircle_mem_holedAnnulus b) r₂] : Fin 2 → Circle → _) i u)) =
      ![roundSlopeCurve 2 (outerCircle_mem_holedAnnulus b) (-r₁),
        roundSlopeCurve (1 / 4) (innerCircle_mem_holedAnnulus b) (-r₂)] := by
    funext i u
    fin_cases i
    · refine Prod.ext rfl ?_
      show (u ^ r₁.num)⁻¹ = u ^ (-r₁).num
      rw [Rat.num_neg_eq_neg_num, zpow_neg]
    · refine Prod.ext rfl ?_
      show (u ^ r₂.num)⁻¹ = u ^ (-r₂).num
      rw [Rat.num_neg_eq_neg_num, zpow_neg]
  rw [hT, hc] at h'
  exact h'

/-- Property (mirror image). The fillings with the opposite slopes are the same spaces:
reversing the direction of the fibres `S¹` changes the sign of both slopes. -/
theorem isPairFilling_neg_iff (b : ℕ) (r₁ r₂ : ℚ) (X : Type*) [TopologicalSpace X] :
    IsPairFilling b (-r₁) (-r₂) X ↔ IsPairFilling b r₁ r₂ X :=
  ⟨fun h => by simpa using h.neg, IsPairFilling.neg⟩

/-! ### The order of the two slopes -/

/-- The inversion `x ↦ x / (2 |x|²)` carries a point of norm `ρ` to a point of norm `1 / (2 ρ)`. -/
theorem norm_div_two_mul_norm_sq {x : ℂ} (hx : x ≠ 0) :
    ‖x / (2 * (‖x‖ : ℂ) ^ 2)‖ = 1 / (2 * ‖x‖) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, norm_norm, Complex.norm_ofNat]
  field_simp

/-- The inversion `x ↦ x / (2 |x|²)` is an involution. -/
theorem div_two_mul_norm_sq_invol {x : ℂ} (hx : x ≠ 0) :
    x / (2 * (‖x‖ : ℂ) ^ 2) / (2 * ((‖x / (2 * (‖x‖ : ℂ) ^ 2)‖ : ℝ) : ℂ) ^ 2) = x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hc : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  rw [norm_div_two_mul_norm_sq hx]
  push_cast
  field_simp

/-- The inversion `x ↦ x / (2 |x|²)` and a round disc orthogonal to the circle of radius `1/√2`:
if `|c|² = 1/2 + ρ²`, then the inversion multiplies `|x - c|² - ρ²` by the positive number
`1 / (2 |x|²)`, so that it carries the disc of radius `ρ` about `c` onto itself. -/
theorem norm_div_two_mul_norm_sq_sub_sq {x c : ℂ} {ρ : ℝ} (hx : x ≠ 0)
    (hc : ‖c‖ ^ 2 = 1 / 2 + ρ ^ 2) :
    ‖x / (2 * (‖x‖ : ℂ) ^ 2) - c‖ ^ 2 - ρ ^ 2 = (‖x - c‖ ^ 2 - ρ ^ 2) / (2 * ‖x‖ ^ 2) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hxc : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  have hy : x / (2 * (‖x‖ : ℂ) ^ 2) = (1 / (2 * ‖x‖ ^ 2) : ℝ) • x := by
    rw [Complex.real_smul]
    push_cast
    field_simp
  rw [hy, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg (by positivity), hc]
  field_simp
  ring

/-- The inversion `x ↦ x / (2 |x|²)` carries the annulus with holes into itself. -/
theorem div_two_mul_norm_sq_mem {b : ℕ} {x : ℂ} (hx : x ∈ holedAnnulus b) :
    x / (2 * (‖x‖ : ℂ) ^ 2) ∈ holedAnnulus b := by
  have hx0 := ne_zero_of_mem_holedAnnulus hx
  rw [mem_holedAnnulus] at hx ⊢
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [norm_div_two_mul_norm_sq hx0]
  refine ⟨⟨?_, ?_⟩, fun j => ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [hx.1.2]
  · rw [div_le_iff₀ (by positivity)]
    linarith [hx.1.1]
  · have hc : ‖holeCentre b j‖ ^ 2 = 1 / 2 + (1 / (4 * (b : ℝ))) ^ 2 := by
      rw [norm_holeCentre, Real.sq_sqrt (by positivity)]
    have h1 := norm_div_two_mul_norm_sq_sub_sq hx0 hc
    have h2 : (1 / (4 * (b : ℝ))) ^ 2 ≤ ‖x - holeCentre b j‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hx.2 j) 2
    have h3 : 0 ≤ (‖x - holeCentre b j‖ ^ 2 - (1 / (4 * (b : ℝ))) ^ 2) / (2 * ‖x‖ ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    rw [← h1] at h3
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

/-- The inversion `x ↦ x / (2 |x|²)` of the annulus with holes: it exchanges the two boundary
circles of the annulus, keeps the direction of every point and carries each hole to itself. -/
noncomputable def holedAnnulusInv (b : ℕ) : holedAnnulus b ≃ₜ holedAnnulus b where
  toFun x := ⟨(x : ℂ) / (2 * (‖(x : ℂ)‖ : ℂ) ^ 2), div_two_mul_norm_sq_mem x.2⟩
  invFun x := ⟨(x : ℂ) / (2 * (‖(x : ℂ)‖ : ℂ) ^ 2), div_two_mul_norm_sq_mem x.2⟩
  left_inv x := Subtype.ext (div_two_mul_norm_sq_invol (ne_zero_of_mem_holedAnnulus x.2))
  right_inv x := Subtype.ext (div_two_mul_norm_sq_invol (ne_zero_of_mem_holedAnnulus x.2))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div continuous_subtype_val (by fun_prop) ?_) _
    intro x
    have hpos : 0 < ‖(x : ℂ)‖ := norm_pos_iff.2 (ne_zero_of_mem_holedAnnulus x.2)
    have hc : (‖(x : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.div continuous_subtype_val (by fun_prop) ?_) _
    intro x
    have hpos : 0 < ‖(x : ℂ)‖ := norm_pos_iff.2 (ne_zero_of_mem_holedAnnulus x.2)
    have hc : (‖(x : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)

/-- The inversion of the annulus with holes carries the circle of radius `ρ` about `0` onto the
circle of radius `1 / (2 ρ)`. -/
theorem image_holedAnnulusInv_norm_eq (b : ℕ) {ρ ρ' : ℝ} (h : 2 * ρ * ρ' = 1) (hρ : 0 < ρ) :
    ((holedAnnulusInv b).prodCongr (Homeomorph.refl Circle)) '' {x | ‖(x.1 : ℂ)‖ = ρ} =
      {x | ‖(x.1 : ℂ)‖ = ρ'} := by
  have hρ' : 0 < ρ' := by
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  ext x
  have hx0 : (x.1 : ℂ) ≠ 0 := ne_zero_of_mem_holedAnnulus x.1.2
  have hpos : 0 < ‖(x.1 : ℂ)‖ := norm_pos_iff.2 hx0
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy0 : (y.1 : ℂ) ≠ 0 := ne_zero_of_mem_holedAnnulus y.1.2
    have hy' : ‖(y.1 : ℂ)‖ = ρ := hy
    show ‖(y.1 : ℂ) / (2 * (‖(y.1 : ℂ)‖ : ℂ) ^ 2)‖ = ρ'
    rw [norm_div_two_mul_norm_sq hy0, hy']
    field_simp
    linarith
  · intro hx
    have hx' : ‖(x.1 : ℂ)‖ = ρ' := hx
    refine ⟨((holedAnnulusInv b).prodCongr (Homeomorph.refl Circle)).symm x, ?_,
      Homeomorph.apply_symm_apply _ x⟩
    show ‖(x.1 : ℂ) / (2 * (‖(x.1 : ℂ)‖ : ℂ) ^ 2)‖ = ρ
    rw [norm_div_two_mul_norm_sq hx0, hx']
    field_simp
    linarith

/-- The inversion of the annulus with holes carries the point `ρ u` of the circle of radius `ρ`
to the point `u / (2 ρ)` in the same direction. -/
theorem holedAnnulusInv_real_mul (b : ℕ) {ρ ρ' : ℝ} (h : 2 * ρ * ρ' = 1) (hρ : 0 < ρ)
    (u : Circle) (x : holedAnnulus b) (hx : (x : ℂ) = (ρ : ℂ) * (u : ℂ)) :
    ((holedAnnulusInv b x : holedAnnulus b) : ℂ) = (ρ' : ℂ) * (u : ℂ) := by
  show (x : ℂ) / (2 * (‖(x : ℂ)‖ : ℂ) ^ 2) = _
  have hn : ‖(x : ℂ)‖ = ρ := by
    rw [hx, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have h' : (2 : ℂ) * ρ * ρ' = 1 := by exact_mod_cast h
  rw [hn, hx, div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc))]
  linear_combination (-(ρ : ℂ) * (u : ℂ)) * h'

/-- The two slopes may be exchanged: the inversion of the annulus with holes exchanges the two
boundary circles of the annulus and keeps their direction, so that it carries the slope `r` of
one circle to the slope `r` of the other one. -/
theorem IsPairFilling.swap {b : ℕ} {r₁ r₂ : ℚ} {X : Type*} [TopologicalSpace X]
    (h : IsPairFilling b r₁ r₂ X) : IsPairFilling b r₂ r₁ X := by
  obtain ⟨hN, hcomp, j, g, hj, hg, hd, hcov, hint, hbd, hmer⟩ :=
    IsDehnFilling.of_homeomorph ((holedAnnulusInv b).prodCongr (Homeomorph.refl Circle)) h
  -- the tori are exchanged
  have hT01 : ((holedAnnulusInv b).prodCongr (Homeomorph.refl Circle)) ''
      {x : holedAnnulus b × Circle | ‖(x.1 : ℂ)‖ = 1 / 4} = {x | ‖(x.1 : ℂ)‖ = 2} :=
    image_holedAnnulusInv_norm_eq b (by norm_num) (by norm_num)
  have hT10 : ((holedAnnulusInv b).prodCongr (Homeomorph.refl Circle)) ''
      {x : holedAnnulus b × Circle | ‖(x.1 : ℂ)‖ = 2} = {x | ‖(x.1 : ℂ)‖ = 1 / 4} :=
    image_holedAnnulusInv_norm_eq b (by norm_num) (by norm_num)
  -- the slopes are exchanged
  have hc01 : ∀ u : Circle, ((holedAnnulusInv b).prodCongr (Homeomorph.refl Circle))
      (roundSlopeCurve (1 / 4) (innerCircle_mem_holedAnnulus b) r₂ u) =
      roundSlopeCurve 2 (outerCircle_mem_holedAnnulus b) r₂ u := fun u =>
    Prod.ext (Subtype.ext (holedAnnulusInv_real_mul b (ρ := 1 / 4) (ρ' := 2) (by norm_num)
      (by norm_num) (u ^ r₂.den) _ rfl)) rfl
  have hc10 : ∀ u : Circle, ((holedAnnulusInv b).prodCongr (Homeomorph.refl Circle))
      (roundSlopeCurve 2 (outerCircle_mem_holedAnnulus b) r₁ u) =
      roundSlopeCurve (1 / 4) (innerCircle_mem_holedAnnulus b) r₁ u := fun u =>
    Prod.ext (Subtype.ext (holedAnnulusInv_real_mul b (ρ := 2) (ρ' := 1 / 4) (by norm_num)
      (by norm_num) (u ^ r₁.den) _ rfl)) rfl
  refine ⟨hN, fun k => ?_, j, fun k => g (Equiv.swap (0 : Fin 2) 1 k), hj, fun k => hg _,
    fun i k hik => hd _ _ ((Equiv.swap (0 : Fin 2) 1).injective.ne hik), ?_, fun k => ?_,
    fun k => ?_, fun k u => ?_⟩
  · -- the two tori are still components of the boundary
    fin_cases k
    · obtain ⟨x, hx, hxT⟩ := hcomp 1
      exact ⟨x, hx, hT01.symm.trans hxT⟩
    · obtain ⟨x, hx, hxT⟩ := hcomp 0
      exact ⟨x, hx, hT10.symm.trans hxT⟩
  · rw [← hcov]
    congr 1
    exact (Equiv.swap (0 : Fin 2) 1).surjective.iUnion_comp fun i => Set.range (g i)
  · fin_cases k
    · show range j ∩ range (g 1) = j '' {x | ‖(x.1 : ℂ)‖ = 2}
      rw [← hT01]
      exact hint 1
    · show range j ∩ range (g 0) = j '' {x | ‖(x.1 : ℂ)‖ = 1 / 4}
      rw [← hT10]
      exact hint 0
  · fin_cases k
    · show g 1 '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | ‖(x.1 : ℂ)‖ = 2}
      rw [← hT01]
      exact hbd 1
    · show g 0 '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | ‖(x.1 : ℂ)‖ = 1 / 4}
      rw [← hT10]
      exact hbd 0
  · fin_cases k
    · show g 1 (solidTorusMeridian u) = j (roundSlopeCurve 2 (outerCircle_mem_holedAnnulus b) r₂ u)
      rw [← hc01 u]
      exact hmer 1 u
    · show g 0 (solidTorusMeridian u) =
        j (roundSlopeCurve (1 / 4) (innerCircle_mem_holedAnnulus b) r₁ u)
      rw [← hc10 u]
      exact hmer 0 u

/-- Property. The order of the two slopes does not matter, for any number of boundary
components: it does not matter which slope is attached along the outer circle. -/
theorem isPairFilling_comm (b : ℕ) (r₁ r₂ : ℚ) (X : Type*) [TopologicalSpace X] :
    IsPairFilling b r₂ r₁ X ↔ IsPairFilling b r₁ r₂ X :=
  ⟨IsPairFilling.swap, IsPairFilling.swap⟩

/-! ### One boundary component -/

/-- The one hole of the annulus with one hole is the disc of radius `1/4` about the point
`3/4`. -/
theorem holedAnnulus_one :
    holedAnnulus 1 = (closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) \ ball (3 / 4 : ℂ) (1 / 4) := by
  have hs : √(1 / 2 + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2) = 3 / 4 := by
    rw [show (1 / 2 + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2 : ℝ) = (3 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hc : holeCentre 1 default = 3 / 4 := by
    rw [holeCentre, hs]
    simp
  have hr : (1 : ℝ) / (4 * ((1 : ℕ) : ℝ)) = 1 / 4 := by norm_num
  rw [holedAnnulus, show (⋃ j : Fin 1, ball (holeCentre 1 j) (1 / (4 * ((1 : ℕ) : ℝ)))) =
    ball (holeCentre 1 default) (1 / (4 * ((1 : ℕ) : ℝ))) from iSup_unique _, hc, hr]

/-- Value. The filling `P(1; α/β, l)`, with one boundary component, any slope on the outer
circle and an integral slope `l` on the inner circle, is the solid torus `D² × S¹`. -/
theorem isPairFilling_one_intCast_iff (r : ℚ) (l : ℤ) (X : Type*) [TopologicalSpace X] :
    IsPairFilling 1 r (l : ℚ) X ↔ Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ X) := by
  obtain ⟨a, c, hac⟩ := exists_den_mul_add_num_mul_eq_one r
  refine (isDehnFilling_congr_set holedAnnulus_one
    (T' := ![{x | ‖(x.1 : ℂ)‖ = 2}, {x | ‖(x.1 : ℂ)‖ = 1 / 4}])
    (c' := fun i u => (Homeomorph.setCongr holedAnnulus_one).prodCongr (Homeomorph.refl Circle)
      ((![roundSlopeCurve 2 (outerCircle_mem_holedAnnulus 1) r,
        roundSlopeCurve (1 / 4) (innerCircle_mem_holedAnnulus 1) (l : ℚ)] :
          Fin 2 → Circle → holedAnnulus 1 × Circle) i u))
    (fun i x x' h1 h2 => ?_) (fun i u => ⟨rfl, rfl⟩)).trans
    (PantsFilling.isDehnFilling_pants_iff l hac rfl rfl (fun t => ⟨?_, rfl⟩)
      (fun t => ⟨?_, ?_⟩) X)
  · fin_cases i
    · show ‖(x.1 : ℂ)‖ = 2 ↔ ‖(x'.1 : ℂ)‖ = 2
      rw [h1]
    · show ‖(x.1 : ℂ)‖ = 1 / 4 ↔ ‖(x'.1 : ℂ)‖ = 1 / 4
      rw [h1]
  · show ((2 : ℝ) : ℂ) * ((t ^ r.den : Circle) : ℂ) = _
    rw [zpow_natCast]
    norm_num
  · show ((1 / 4 : ℝ) : ℂ) * ((t ^ (l : ℚ).den : Circle) : ℂ) = _
    rw [Rat.den_intCast, pow_one]
    norm_num
  · show t ^ (l : ℚ).num = t ^ l
    rw [Rat.num_intCast]

/-- Value. The filling `P(1; α/β)`, that is `P(1; α/β, 0)`, is the solid torus `D² × S¹`
for every slope: the slope `0` closes the inner circle, and a disc times the circle filled along
its boundary torus, with one boundary torus left, is a solid torus. -/
theorem isPairFilling_one_right_zero_iff (r : ℚ) (X : Type*) [TopologicalSpace X] :
    IsPairFilling 1 r 0 X ↔ Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ X) := by
  simpa using isPairFilling_one_intCast_iff r 0 X

/-- Value. The filling `P(1; l, α/β)`, with an integral slope `l` on the outer circle and any
slope on the inner circle, is the solid torus `D² × S¹` as well. -/
theorem isPairFilling_one_intCast_left_iff (l : ℤ) (r : ℚ) (X : Type*)
    [TopologicalSpace X] :
    IsPairFilling 1 (l : ℚ) r X ↔ Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ X) :=
  (isPairFilling_comm 1 r (l : ℚ) X).trans (isPairFilling_one_intCast_iff r l X)

/-- Example. The solid torus `D² × S¹` is `P(1; 1/2, 0)`, with one singular fibre, and
`P(1; 0, 0)`, with none. -/
theorem isPairFilling_one_half_zero_solidTorus :
    IsPairFilling 1 (1 / 2) 0 (closedBall (0 : ℂ) 1 × Circle) ∧
      IsPairFilling 1 0 0 (closedBall (0 : ℂ) 1 × Circle) :=
  ⟨(isPairFilling_one_right_zero_iff _ _).2 ⟨Homeomorph.refl _⟩,
    (isPairFilling_one_right_zero_iff _ _).2 ⟨Homeomorph.refl _⟩⟩

/-- Non-example. The three-sphere is not `P(1; α/β, l)`: a manifold with one boundary
component left is not closed, and indeed the solid torus is not simply connected. -/
theorem not_isPairFilling_one_sphere (r : ℚ) (l : ℤ) :
    ¬ IsPairFilling 1 r (l : ℚ) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  intro h
  obtain ⟨f⟩ := (isPairFilling_one_intCast_iff r l _).1 h
  have h3 : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact Circle.not_simplyConnectedSpace_prod (closedBall (0 : ℂ) 1)
    f.toHomotopyEquiv.simplyConnectedSpace

/-! ### Two boundary components -/

/-- The two holes of the annulus with two holes are the discs of radius `1/8` about the points
`√(33/64)` and `-√(33/64)` of the real axis. -/
theorem holedAnnulus_two :
    holedAnnulus 2 = (closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) \
      (ball ((√(33 / 64) : ℝ) : ℂ) (1 / 8) ∪ ball (-((√(33 / 64) : ℝ) : ℂ)) (1 / 8)) := by
  have hs : (1 / 2 + (1 / (4 * ((2 : ℕ) : ℝ))) ^ 2 : ℝ) = 33 / 64 := by norm_num
  have hc0 : holeCentre 2 0 = ((√(33 / 64) : ℝ) : ℂ) := by
    rw [holeCentre, hs]
    simp
  have hc1 : holeCentre 2 1 = -((√(33 / 64) : ℝ) : ℂ) := by
    have h : (2 * Real.pi * ((1 : Fin 2) : ℕ) / ((2 : ℕ) : ℝ) : ℝ) = Real.pi := by
      simp
    rw [holeCentre, hs, h, Circle.coe_exp, Complex.exp_pi_mul_I]
    ring
  have hr : (1 : ℝ) / (4 * ((2 : ℕ) : ℝ)) = 1 / 8 := by norm_num
  have hu : (⋃ j : Fin 2, ball (holeCentre 2 j) (1 / (4 * ((2 : ℕ) : ℝ)))) =
      ball (holeCentre 2 0) (1 / (4 * ((2 : ℕ) : ℝ))) ∪
        ball (holeCentre 2 1) (1 / (4 * ((2 : ℕ) : ℝ))) := by
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  rw [holedAnnulus, hu, hc0, hc1, hr]

/-- Value. The filling `P(2; )`, that is `P(2; 0, 0)`, with two boundary components and
no singular fibre, is the product of the annulus and the circle: the slope `0` closes the two
boundary circles of the annulus with two holes, and a sphere with two holes is an annulus. -/
theorem isPairFilling_two_zero_zero_iff (X : Type*) [TopologicalSpace X] :
    IsPairFilling 2 0 0 X ↔
      Nonempty (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle ≃ₜ X) := by
  have hs : (0 : ℝ) < √(33 / 64) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (√(33 / 64) : ℝ) ^ 2 = 33 / 64 := Real.sq_sqrt (by norm_num)
  refine (isDehnFilling_congr_set holedAnnulus_two
    (T' := ![{x | ‖(x.1 : ℂ)‖ = 2}, {x | ‖(x.1 : ℂ)‖ = 1 / 4}])
    (c' := fun i u => (Homeomorph.setCongr holedAnnulus_two).prodCongr (Homeomorph.refl Circle)
      ((![roundSlopeCurve 2 (outerCircle_mem_holedAnnulus 2) 0,
        roundSlopeCurve (1 / 4) (innerCircle_mem_holedAnnulus 2) 0] :
          Fin 2 → Circle → holedAnnulus 2 × Circle) i u))
    (fun i x x' h1 h2 => ?_) (fun i u => ⟨rfl, rfl⟩)).trans
    (TwoHoleFilling.isDehnFilling_twoHoles_iff hs hs2 rfl rfl (fun t => ⟨?_, ?_⟩)
      (fun t => ⟨?_, ?_⟩) X)
  · fin_cases i
    · show ‖(x.1 : ℂ)‖ = 2 ↔ ‖(x'.1 : ℂ)‖ = 2
      rw [h1]
    · show ‖(x.1 : ℂ)‖ = 1 / 4 ↔ ‖(x'.1 : ℂ)‖ = 1 / 4
      rw [h1]
  · show ((2 : ℝ) : ℂ) * ((t ^ (0 : ℚ).den : Circle) : ℂ) = _
    rw [Rat.den_zero, pow_one]
    norm_num
  · show t ^ (0 : ℚ).num = 1
    rw [Rat.num_zero, zpow_zero]
  · show ((1 / 4 : ℝ) : ℂ) * ((t ^ (0 : ℚ).den : Circle) : ℂ) = _
    rw [Rat.den_zero, pow_one]
    push_cast
    ring
  · show t ^ (0 : ℚ).num = 1
    rw [Rat.num_zero, zpow_zero]

/-- Non-example. The three-sphere is not `P(2; )`: the product of an annulus and the circle is
not simply connected. -/
theorem not_isPairFilling_two_zero_zero_sphere :
    ¬ IsPairFilling 2 0 0 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  intro h
  obtain ⟨f⟩ := (isPairFilling_two_zero_zero_iff _).1 h
  have h3 : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : Nonempty ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) := ⟨⟨1, by
    rw [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff]
    norm_num⟩⟩
  exact Circle.not_simplyConnectedSpace_prod (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)))
    f.toHomotopyEquiv.simplyConnectedSpace


/-! ### The values of `M(g, b; r)` -/

/-- Value. `M(0, 0; α₁/β₁, α₂/β₂)` is the three-sphere exactly when `α₁ β₂ + α₂ β₁ = ± 1`. -/
theorem isSeifertManifold_zero_sphere_iff (r₁ r₂ : ℚ) :
    IsSeifertManifold 0 0 [r₁, r₂] (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      r₁.num * r₂.den + r₂.num * r₁.den = 1 ∨ r₁.num * r₂.den + r₂.num * r₁.den = -1 := by
  rw [isSeifertManifold_pair_iff', isPairFilling_zero_sphere_iff, Rat.num_neg_eq_neg_num,
    Rat.den_neg_eq_den, neg_mul, sub_neg_eq_add]

/-- Value. With the second slope reversed the criterion is `α₁ β₂ - α₂ β₁ = ± 1`. -/
theorem isSeifertManifold_zero_neg_sphere_iff (r₁ r₂ : ℚ) :
    IsSeifertManifold 0 0 [r₁, -r₂] (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      r₁.num * r₂.den - r₂.num * r₁.den = 1 ∨ r₁.num * r₂.den - r₂.num * r₁.den = -1 := by
  rw [isSeifertManifold_pair_iff, isPairFilling_zero_sphere_iff]

/-- Example. The three-sphere is `M(0, 0; 1/2, -1/3)`, with fibres of multiplicity 2 and 3. -/
theorem isSeifertManifold_zero_half_neg_third_sphere :
    IsSeifertManifold 0 0 [1 / 2, -1 / 3] (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isSeifertManifold_zero_sphere_iff]
  have h1 : (1 / 2 : ℚ).num = 1 := by norm_num
  have h2 : (1 / 2 : ℚ).den = 2 := by norm_num
  have h3 : (-1 / 3 : ℚ).num = -1 := by norm_num
  have h4 : (-1 / 3 : ℚ).den = 3 := by norm_num
  rw [h1, h2, h3, h4]
  norm_num

/-- Non-example. The three-sphere is not `M(0, 0; 1/3, 1/5)`, which has first homology of order
`5 + 3 = 8`; reversing the second circle would give `5 - 3 = 2`, again not the sphere. -/
theorem not_isSeifertManifold_zero_third_fifth_sphere :
    ¬ IsSeifertManifold 0 0 [1 / 3, 1 / 5] (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isSeifertManifold_zero_sphere_iff]
  have h1 : (1 / 3 : ℚ).num = 1 := by norm_num
  have h2 : (1 / 3 : ℚ).den = 3 := by norm_num
  have h3 : (1 / 5 : ℚ).num = 1 := by norm_num
  have h4 : (1 / 5 : ℚ).den = 5 := by norm_num
  rw [h1, h2, h3, h4]
  norm_num

/-- Value (change of section). For every number of boundary tori and every integer `n`,
`M(0, b; r₁ + n, r₂ - n)` is `M(0, b; r₁, r₂)`: the twist `(z, t) ↦ (z, t (z/|z|) ^ n)` of the
bundle adds `n` to the slope over the outer circle and takes `n` from the slope over the inner
one, since both are oriented as boundary of the base. The fractions are thus determined up to
such changes, as the notation requires. -/
theorem isSeifertManifold_shift_iff (b : ℕ) (r₁ r₂ : ℚ) (n : ℤ) (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 b [r₁ + n, r₂ - n] X ↔ IsSeifertManifold 0 b [r₁, r₂] X := by
  have one_way : ∀ (s₁ s₂ : ℚ) (k : ℤ), IsSeifertManifold 0 b [s₁, s₂] X →
      IsSeifertManifold 0 b [s₁ + k, s₂ - k] X := by
    intro s₁ s₂ k h
    rw [isSeifertManifold_genus_zero_iff] at h ⊢
    let dir : holedAnnulus b → Circle := fun z => ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (ne_zero_of_mem_holedAnnulus z.2))]⟩
    have hdir : Continuous dir := Continuous.subtype_mk
      (continuous_subtype_val.div
        (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
        fun z => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ne_zero_of_mem_holedAnnulus z.2))) _
    let e : holedAnnulus b × Circle ≃ₜ holedAnnulus b × Circle :=
      { toFun := fun x => (x.1, x.2 * dir x.1 ^ k)
        invFun := fun x => (x.1, x.2 * (dir x.1 ^ k)⁻¹)
        left_inv := fun x => by simp
        right_inv := fun x => by simp
        continuous_toFun :=
          continuous_fst.prodMk (continuous_snd.mul ((hdir.comp continuous_fst).zpow k))
        continuous_invFun :=
          continuous_fst.prodMk (continuous_snd.mul ((hdir.comp continuous_fst).zpow k).inv) }
    have hT : ∀ i : Fin (b + 2), e '' boundaryTorus b i = boundaryTorus b i := fun i => by
      rw [e.image_eq_preimage_symm]
      rfl
    have hd : ∀ (ρ : ℝ) (u : Circle) (z : holedAnnulus b), 0 < ρ →
        (z : ℂ) = (ρ : ℂ) * (u : ℂ) → dir z = u := fun ρ u z hρ hz => by
      refine Circle.ext ?_
      show (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = (u : ℂ)
      rw [hz, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
    have key : ∀ (s : ℚ) (m : ℤ), (s + m).num = s.num + m * s.den := fun s m => by
      have h' := Rat.mul_den_eq_num (s + m)
      rw [Rat.add_intCast_den, add_mul, Rat.mul_den_eq_num] at h'
      exact_mod_cast h'.symm
    have h' : IsDehnFilling (holedAnnulus b × Circle)
        (fun i : Fin 2 => e '' boundaryTorus b (i.castLE (by omega)))
        (fun (i : Fin 2) u =>
          e (slopeCurve (boundaryCircle b (i.castLE (by omega))) ([s₁, s₂].getD i 0) u)) X :=
      h.of_homeomorph e
    have hc : (fun (i : Fin 2) u =>
          e (slopeCurve (boundaryCircle b (i.castLE (by omega))) ([s₁, s₂].getD i 0) u)) =
        fun i : Fin 2 => slopeCurve (boundaryCircle b (i.castLE (by omega)))
          ([s₁ + k, s₂ - k].getD i 0) := by
      funext i t
      symm
      fin_cases i
      · have h0 : dir (boundaryCircle b 0 (t ^ s₁.den)) = t ^ s₁.den :=
          hd 2 _ _ two_pos (coe_boundaryCircle_zero b _)
        show (boundaryCircle b 0 (t ^ (s₁ + k).den), t ^ (s₁ + k).num) =
          (boundaryCircle b 0 (t ^ s₁.den), t ^ s₁.num * dir (boundaryCircle b 0 (t ^ s₁.den)) ^ k)
        rw [h0, Rat.add_intCast_den, key, ← zpow_natCast t s₁.den, ← zpow_mul, ← zpow_add,
          mul_comm k]
      · have h1 : dir (boundaryCircle b 1 (t ^ s₂.den)) = (t ^ s₂.den)⁻¹ :=
          hd (1 / 4) _ _ (by norm_num) (coe_boundaryCircle_one b _)
        show (boundaryCircle b 1 (t ^ (s₂ - k).den), t ^ (s₂ - k).num) =
          (boundaryCircle b 1 (t ^ s₂.den), t ^ s₂.num * dir (boundaryCircle b 1 (t ^ s₂.den)) ^ k)
        rw [h1, sub_eq_add_neg s₂, ← Int.cast_neg, Rat.add_intCast_den, key,
          ← zpow_natCast t s₂.den, ← zpow_neg, ← zpow_mul, ← zpow_add]
        congr 1
        congr 1
        ring
    rw [hc, funext fun i : Fin 2 => hT (i.castLE (by omega))] at h'
    exact h'
  refine ⟨fun h => ?_, one_way r₁ r₂ n⟩
  have h' := one_way _ _ (-n) h
  rwa [Int.cast_neg, add_neg_cancel_right, sub_neg_eq_add, sub_add_cancel] at h'

/-- Value. An integral slope gives no singular fibre and only shifts the other slope:
`M(0, b; r, n)` is `M(0, b; r + n)`. -/
theorem isSeifertManifold_intCast_right_iff (b : ℕ) (r : ℚ) (n : ℤ) (X : Type*)
    [TopologicalSpace X] :
    IsSeifertManifold 0 b [r, n] X ↔ IsSeifertManifold 0 b [r + n] X := by
  rw [← isSeifertManifold_shift_iff b r n n X, sub_self,
    (isSeifertManifold_append_zero_iff 0 b (r + n) X).1]

/-- Value (sign of the criterion). No rule invariant under the changes of section can be the
criterion `α₁β₂ - α₂β₁ = ±1`: it holds for `(1/2, 1/3)` and fails for `(3/2, -2/3)`, which by
`isSeifertManifold_shift_iff` give the same manifold, of first homology of order five. -/
theorem minus_criterion_not_invariant :
    (1 / 2 : ℚ).num * (1 / 3 : ℚ).den - (1 / 3 : ℚ).num * (1 / 2 : ℚ).den = 1 ∧
      ((1 / 2 : ℚ) + (1 : ℤ)).num * ((1 / 3 : ℚ) - (1 : ℤ)).den -
        ((1 / 3 : ℚ) - (1 : ℤ)).num * ((1 / 2 : ℚ) + (1 : ℤ)).den = 13 ∧
      ¬ IsSeifertManifold 0 0 [1 / 2, 1 / 3] (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      ∀ (X : Type) (_ : TopologicalSpace X),
        IsSeifertManifold 0 0 [(1 / 2 : ℚ) + (1 : ℤ), (1 / 3 : ℚ) - (1 : ℤ)] X ↔
          IsSeifertManifold 0 0 [1 / 2, 1 / 3] X := by
  refine ⟨by norm_num, by norm_num, ?_, fun X _ => isSeifertManifold_shift_iff 0 _ _ 1 X⟩
  rw [isSeifertManifold_zero_sphere_iff]
  norm_num

/-- Value (the parameters of a torus knot). For `p = 3`, `q = 5`, `m = 2`, `l = 1`, so that
`p m - l q = 1`, no filling of `M(0, 1; m/q, l/p)` by an integral slope is the three-sphere,
while `M(0, 0; m/q, -l/p)` is: the complement of the knot is `M(0, 1; m/q, -l/p)`. -/
theorem isSeifertManifold_torusKnot_slope_sign :
    (∀ n : ℤ, ¬ IsSeifertManifold 0 0 [2 / 5, (1 / 3 : ℚ) + n]
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      IsSeifertManifold 0 0 [2 / 5, -(1 / 3)] (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  constructor
  · intro n
    rw [isSeifertManifold_zero_sphere_iff, Rat.add_intCast_den]
    have h := Rat.mul_den_eq_num ((1 / 3 : ℚ) + n)
    have hd : (1 / 3 : ℚ).den = 3 := by norm_num
    rw [Rat.add_intCast_den, hd] at h
    have hn : ((1 / 3 : ℚ) + n).num = 1 + 3 * n := by
      have h' : (((1 / 3 : ℚ) + n).num : ℚ) = 1 + 3 * n := by
        rw [← h]
        push_cast
        ring
      exact_mod_cast h'
    have h1 : (2 / 5 : ℚ).num = 2 := by norm_num
    have h2 : (2 / 5 : ℚ).den = 5 := by norm_num
    rw [hn, hd, h1, h2]
    omega
  · rw [isSeifertManifold_zero_sphere_iff]
    norm_num

/-- Value. For `p m - l q = 1` the three-sphere is `M(0, 0; m/q, -l/p)`, the Seifert link
`S(p, q)` being made of regular fibres of it. -/
theorem isSeifertManifold_zero_sphere_of_det {p q m l : ℤ} (hp : 0 < p) (hq : 0 < q)
    (h : p * m - l * q = 1) :
    IsSeifertManifold 0 0 [(m : ℚ) / q, -((l : ℚ) / p)]
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isSeifertManifold_zero_sphere_iff]
  have h1 : IsCoprime m q := ⟨p, -l, by linarith⟩
  have h2 : IsCoprime (-l) p := ⟨q, m, by linarith⟩
  rw [← neg_div, ← Int.cast_neg]
  rw [Rat.num_div_eq_of_coprime hq (Int.isCoprime_iff_gcd_eq_one.1 h1),
    Rat.num_div_eq_of_coprime hp (Int.isCoprime_iff_gcd_eq_one.1 h2),
    Rat.den_div_eq_of_coprime hq (Int.isCoprime_iff_gcd_eq_one.1 h1),
    Rat.den_div_eq_of_coprime hp (Int.isCoprime_iff_gcd_eq_one.1 h2)]
  left
  linarith

/-- Value. The fundamental group of `M(0, 0; α₁/β₁, α₂/β₂)` is cyclic of order
`|α₁ β₂ + α₂ β₁|`. -/
theorem IsSeifertManifold.nonempty_fundamentalGroup_mulEquiv {r₁ r₂ : ℚ} {X : Type*}
    [TopologicalSpace X] (h : IsSeifertManifold 0 0 [r₁, r₂] X) (x : X) :
    Nonempty (FundamentalGroup X x ≃*
      Multiplicative (ZMod (r₁.num * r₂.den + r₂.num * r₁.den).natAbs)) := by
  have h' := IsPairFilling.nonempty_fundamentalGroup_mulEquiv
    ((isSeifertManifold_pair_iff' 0 r₁ r₂ X).1 h) x
  rwa [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, neg_mul, sub_neg_eq_add] at h'

/-- Value. `M(0, 0; p/a)` is the lens space `L(p, a)`, for coprime `p, a ≥ 1`. -/
theorem isSeifertManifold_zero_lensSpace_iff (p a : ℕ) (hp : 0 < p) (ha : 0 < a)
    (hpa : Nat.Coprime p a) (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 0 [(p : ℚ) / a] X ↔ Nonempty (LensSpace p a ≃ₜ X) := by
  rw [(isSeifertManifold_append_zero_iff 0 0 _ X).1, isSeifertManifold_pair_iff', neg_zero]
  exact isPairFilling_zero_right_zero_lensSpace_iff p a hp ha hpa X

/-- Value. `M(0, 0; )` is `S² × S¹`. -/
theorem isSeifertManifold_zero_nil_iff (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 0 [] X ↔
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle ≃ₜ X) := by
  rw [(isSeifertManifold_append_zero_iff 0 0 0 X).2, isSeifertManifold_pair_iff', neg_zero]
  exact isPairFilling_zero_zero_zero_iff X

/-- Value. `M(0, 1; α/β)` is the solid torus, for every slope. -/
theorem isSeifertManifold_one_singleton_iff (r : ℚ) (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 1 [r] X ↔ Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ X) := by
  rw [(isSeifertManifold_append_zero_iff 0 1 r X).1, isSeifertManifold_pair_iff', neg_zero]
  exact isPairFilling_one_right_zero_iff r X

/-- Example. The solid torus is `M(0, 1; 1/2)`, with one singular fibre. -/
theorem isSeifertManifold_one_half_solidTorus :
    IsSeifertManifold 0 1 [1 / 2] (closedBall (0 : ℂ) 1 × Circle) :=
  (isSeifertManifold_one_singleton_iff _ _).2 ⟨Homeomorph.refl _⟩

/-- Value. `M(0, 2; )` is the product of the annulus and the circle. -/
theorem isSeifertManifold_two_nil_iff (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 2 [] X ↔
      Nonempty (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle ≃ₜ X) := by
  rw [(isSeifertManifold_append_zero_iff 0 2 0 X).2, isSeifertManifold_pair_iff', neg_zero]
  exact isPairFilling_two_zero_zero_iff X

/-- Non-example. The three-sphere is not `M(0, 1; α/β)`, which has boundary. -/
theorem not_isSeifertManifold_one_singleton_sphere (r : ℚ) :
    ¬ IsSeifertManifold 0 1 [r] (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [(isSeifertManifold_append_zero_iff 0 1 r _).1, isSeifertManifold_pair_iff', neg_zero]
  exact_mod_cast not_isPairFilling_one_sphere r 0

/-- Property. The order of two slopes does not matter, for any number of free boundary tori. -/
theorem isSeifertManifold_swap_iff (b : ℕ) (r₁ r₂ : ℚ) (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 b [r₂, r₁] X ↔ IsSeifertManifold 0 b [r₁, r₂] X := by
  rw [isSeifertManifold_pair_iff', isSeifertManifold_pair_iff',
    ← isPairFilling_neg_iff b r₂ (-r₁), neg_neg, isPairFilling_comm b r₁ (-r₂)]

/-- Property (mirror image). The opposite slopes give the same space. -/
theorem isSeifertManifold_map_neg_iff (b : ℕ) (r₁ r₂ : ℚ) (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 b [-r₁, -r₂] X ↔ IsSeifertManifold 0 b [r₁, r₂] X := by
  rw [isSeifertManifold_pair_iff', isSeifertManifold_pair_iff', isPairFilling_neg_iff]

/-- Value (three slopes). A slope `0` among three gives no singular fibre, also when the third
slope sits on the circle of a hole: `M(0, 0; r₁, 0, r₂)` is the three-sphere exactly when
`α₁ β₂ + α₂ β₁ = ± 1`, as `M(0, 0; r₁, r₂)` is. -/
theorem isSeifertManifold_middle_zero_sphere_iff (r₁ r₂ : ℚ) :
    IsSeifertManifold 0 0 [r₁, 0, r₂] (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      r₁.num * r₂.den + r₂.num * r₁.den = 1 ∨ r₁.num * r₂.den + r₂.num * r₁.den = -1 := by
  have hc : holeCentre 1 0 = 3 / 4 := by
    have hs : √(1 / 2 + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2) = 3 / 4 := by
      rw [show (1 / 2 + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2 : ℝ) = (3 / 4) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [holeCentre, hs]
    simp
  have hρ : (((1 / (4 * ((1 : ℕ) : ℝ))) : ℝ) : ℂ) = 1 / 4 := by norm_num
  rw [isSeifertManifold_genus_zero_iff]
  let T' : Fin 3 → Set (PantsFilling.Pants × Circle) :=
    ![{x | ‖(x.1 : ℂ)‖ = 2}, {x | ‖(x.1 : ℂ)‖ = 1 / 4}, {x | ‖(x.1 : ℂ) - 3 / 4‖ = 1 / 4}]
  let γ : Fin 3 → Circle → PantsFilling.Pants × Circle := fun i u =>
    (Homeomorph.setCongr holedAnnulus_one).prodCongr (Homeomorph.refl Circle)
      (slopeCurve (boundaryCircle 1 (i.castLE (by omega))) ([r₁, 0, r₂].getD i 0) u)
  have hiff := isDehnFilling_congr_set (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    holedAnnulus_one (T := fun i : Fin 3 => boundaryTorus 1 (i.castLE (by omega)))
    (c := fun i : Fin 3 => slopeCurve (boundaryCircle 1 (i.castLE (by omega)))
      ([r₁, 0, r₂].getD i 0))
    (T' := T') (c' := γ) (fun i x x' h1 h2 => by
      fin_cases i
      · show x ∈ boundaryTorus 1 0 ↔ ‖(x'.1 : ℂ)‖ = 2
        rw [boundaryTorus_zero, h1]
        rfl
      · show x ∈ boundaryTorus 1 1 ↔ ‖(x'.1 : ℂ)‖ = 1 / 4
        rw [boundaryTorus_one, h1]
        rfl
      · show x ∈ boundaryTorus 1 (0 : Fin 1).succ.succ ↔ ‖(x'.1 : ℂ) - 3 / 4‖ = 1 / 4
        rw [boundaryTorus_succ_succ, h1, hc]
        norm_num)
    (fun i u => ⟨rfl, rfl⟩)
  refine hiff.trans ?_
  -- the curve over the hole, run backwards
  let γ' : Fin 3 → Circle → PantsFilling.Pants × Circle :=
    ![γ 0, γ 1, fun u => γ 2 u⁻¹]
  have hrev : ∀ X : Type, ∀ _ : TopologicalSpace X,
      IsDehnFilling (PantsFilling.Pants × Circle) T' γ X ↔
        IsDehnFilling (PantsFilling.Pants × Circle) T' γ' X := fun X _ => by
    constructor <;> intro h <;> refine h.of_inv_curve fun i => ?_ <;> fin_cases i
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · refine Or.inr ?_
      show γ 2 = fun u => γ 2 u⁻¹⁻¹
      simp only [inv_inv]
  refine (hrev _ inferInstance).trans ?_
  have hco : ∀ q : ℚ, IsCoprime ((q.den : ℕ) : ℤ) q.num := fun q => by
    obtain ⟨a, b, h⟩ := exists_den_mul_add_num_mul_eq_one q
    exact ⟨a, b, h⟩
  have key := PantsFilling.isDehnFilling_zero_inner_sphere_iff (T := T') (γ := γ')
    (α₁ := r₁.num) (β₁ := r₁.den) (α₂ := -r₂.num) (β₂ := r₂.den) rfl rfl rfl
    (fun t => ⟨by
      show ((2 : ℝ) : ℂ) * ((t ^ r₁.den : Circle) : ℂ) = _
      rw [zpow_natCast]
      norm_num, rfl⟩)
    (fun t => ⟨by
      show ((1 / 4 : ℝ) : ℂ) * (((t ^ (0 : ℚ).den)⁻¹ : Circle) : ℂ) = _
      rw [Rat.den_zero, pow_one]
      norm_num, by
      show t ^ (0 : ℚ).num = 1
      rw [Rat.num_zero, zpow_zero]⟩)
    (fun t => ⟨by
      show holeCentre 1 0 + ((1 / (4 * ((1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        ((((t⁻¹) ^ r₂.den)⁻¹ : Circle) : ℂ) = _
      rw [hc, hρ, inv_pow, inv_inv, zpow_natCast], by
      show (t⁻¹) ^ r₂.num = t ^ (-r₂.num)
      rw [inv_zpow, zpow_neg]⟩)
    (hco r₁) ((hco r₂).neg_right)
  rw [key, neg_mul, sub_neg_eq_add]

/-- Example (three slopes). The three-sphere is `M(0, 0; 1/2, 0, -1/3)`. -/
theorem isSeifertManifold_half_zero_neg_third_sphere :
    IsSeifertManifold 0 0 [1 / 2, 0, -1 / 3] (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isSeifertManifold_middle_zero_sphere_iff]
  have h1 : (1 / 2 : ℚ).num = 1 := by norm_num
  have h2 : (1 / 2 : ℚ).den = 2 := by norm_num
  have h3 : (-1 / 3 : ℚ).num = -1 := by norm_num
  have h4 : (-1 / 3 : ℚ).den = 3 := by norm_num
  rw [h1, h2, h3, h4]
  norm_num

/-! ### A handle -/

/-- The round annulus times the circle is the filling of the sphere with four holes times the
circle along two tori with the slope `0`, the annulus with two holes being mapped by
`z ↦ (z - a) / (z + a)`. -/
theorem exists_twoHoleFilling (hs : (0 : ℝ) < √(33 / 64)) (hs2 : (√(33 / 64) : ℝ) ^ 2 = 33 / 64) :
    ∃ j : holedAnnulus 2 × Circle →
      TwoHoleFilling.RoundAnn (8 * (√(33 / 64) - TwoHoleFilling.focus)) × Circle,
      IsDehnFillingVia j (fun i : Fin 2 => boundaryTorus 2 (i.castLE (by omega)))
          (fun i => slopeCurve (boundaryCircle 2 (i.castLE (by omega)))
            (([] : List ℚ).getD i 0)) ∧
        ∀ x, ((j x).1 : ℂ) = TwoHoleFilling.mob TwoHoleFilling.focus (x.1 : ℂ) ∧
          (j x).2 = x.2 := by
  set s : ℝ := √(33 / 64) with hsdef
  let e : holedAnnulus 2 ≃ₜ TwoHoleFilling.TwoHoles s := Homeomorph.setCongr holedAnnulus_two
  have hmem : ∀ (ρ : ℝ) (u : Circle), (ρ : ℂ) * (u : ℂ) ∈ holedAnnulus 2 →
      (ρ : ℂ) * (u : ℂ) ∈ TwoHoleFilling.TwoHoles s := fun ρ u h => by
    rw [holedAnnulus_two] at h
    exact h
  have hg := (TwoHoleFilling.isDehnFillingGluing_twoHoles hs hs2
    (c := ![fun u => ⟨_, hmem 2 u (outerCircle_mem_holedAnnulus 2 u)⟩,
      fun u => ⟨_, hmem (1 / 4) u (innerCircle_mem_holedAnnulus 2 u)⟩])
    (fun u => by
      show ((2 : ℝ) : ℂ) * (u : ℂ) = _
      norm_num)
    (fun u => by
      show ((1 / 4 : ℝ) : ℂ) * (u : ℂ) = _
      push_cast
      ring)).of_homeomorph (e.prodCongr (Homeomorph.refl Circle)).symm
  -- the inner meridian is run backwards
  choose ρ hρn hρb using fun i : Fin 2 => exists_homeomorph_disc_of_circle
    (![Homeomorph.refl Circle, Homeomorph.inv Circle] i)
  let T : Fin 2 → Set (holedAnnulus 2 × Circle) :=
    fun i => boundaryTorus 2 (i.castLE (by omega))
  let c : Fin 2 → Circle → holedAnnulus 2 × Circle :=
    fun i => slopeCurve (boundaryCircle 2 (i.castLE (by omega))) (([] : List ℚ).getD i 0)
  have hY := hg.comp_homeomorph (fun i => (ρ i).prodCongr (Homeomorph.refl Circle))
    (fun i x => hρn i x.1) (c' := c) (fun i u => by
      have h1 : ((ρ i).prodCongr (Homeomorph.refl Circle)) (solidTorusMeridian u) =
          solidTorusMeridian (![Homeomorph.refl Circle, Homeomorph.inv Circle] i u) :=
        Prod.ext (hρb i u) rfl
      rw [h1]
      refine (hg.2.2.2.2.2.2 i _).trans (congrArg _ ?_)
      fin_cases i <;> refine Prod.ext (Subtype.ext ?_) ?_
      · show ((2 : ℝ) : ℂ) * (u : ℂ) = ((2 : ℝ) : ℂ) * ((u ^ (0 : ℚ).den : Circle) : ℂ)
        rw [Rat.den_zero, pow_one]
      · show (1 : Circle) = u ^ (0 : ℚ).num
        rw [Rat.num_zero, zpow_zero]
      · show ((1 / 4 : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ) =
          ((1 / 4 : ℝ) : ℂ) * (((u ^ (0 : ℚ).den)⁻¹ : Circle) : ℂ)
        rw [Rat.den_zero, pow_one]
      · show (1 : Circle) = u ^ (0 : ℚ).num
        rw [Rat.num_zero, zpow_zero])
  set j : holedAnnulus 2 × Circle → TwoHoleFilling.RoundAnn (8 * (s - TwoHoleFilling.focus)) ×
      Circle := Prod.map (TwoHoleFilling.base hs hs2) id ∘
        (e.prodCongr (Homeomorph.refl Circle)).symm.symm with hjdef
  have hT : (fun i : Fin 2 => (e.prodCongr (Homeomorph.refl Circle)).symm ''
      {x | x.1 ∈ (![{z | ‖(z : ℂ)‖ = 2}, {z | ‖(z : ℂ)‖ = 1 / 4}] :
        Fin 2 → Set (TwoHoleFilling.TwoHoles s)) i}) = T := by
    funext i
    rw [Homeomorph.image_eq_preimage_symm]
    fin_cases i
    · exact (boundaryTorus_zero 2).symm
    · exact (boundaryTorus_one 2).symm
  rw [hT] at hY
  exact ⟨j, ⟨_, hY⟩, fun x => ⟨rfl, rfl⟩⟩

/-- Value (genus one). `M(1, 0; )`, the circle bundle with a section over the torus, is the
three-torus `S¹ × S¹ × S¹`. -/
theorem isSeifertManifold_genus_one_iff (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 1 0 [] X ↔ Nonempty (Circle × Circle × Circle ≃ₜ X) := by
  have hs : (0 : ℝ) < √(33 / 64) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (√(33 / 64) : ℝ) ^ 2 = 33 / 64 := Real.sq_sqrt (by norm_num)
  set s : ℝ := √(33 / 64) with hsdef
  obtain ⟨j, hvia, hjmob⟩ := exists_twoHoleFilling hs hs2
  have hρ2 : ((1 / (4 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) = 1 / 8 := by norm_num
  have hc0 : holeCentre 2 0 = (s : ℂ) := by
    have hh : (1 / 2 + (1 / (4 * ((2 : ℕ) : ℝ))) ^ 2 : ℝ) = 33 / 64 := by norm_num
    rw [holeCentre, hh]
    simp [hsdef]
  have hc1 : holeCentre 2 1 = -(s : ℂ) := by
    have hh : (1 / 2 + (1 / (4 * ((2 : ℕ) : ℝ))) ^ 2 : ℝ) = 33 / 64 := by norm_num
    have h : (2 * Real.pi * ((1 : Fin 2) : ℕ) / ((2 : ℕ) : ℝ) : ℝ) = Real.pi := by simp
    rw [holeCentre, hh, h, Circle.coe_exp, Complex.exp_pi_mul_I, hsdef]
    ring
  have hj0 : ∀ u t : Circle, j (boundaryCircle 2 (0 : Fin 2).succ.succ u, t) =
      (TwoHoleFilling.handleMap hs hs2 (0, u⁻¹), t) := fun u t => by
    refine Prod.ext (Subtype.ext ?_) (hjmob _).2
    rw [(hjmob _).1, TwoHoleFilling.coe_handleMap_zero]
    rw [coe_boundaryCircle_succ_succ, hc0, hρ2]
  have hj1 : ∀ u t : Circle, j (boundaryCircle 2 (1 : Fin 2).succ.succ u, t) =
      (TwoHoleFilling.handleMap hs hs2 (1, u), t) := fun u t => by
    refine Prod.ext (Subtype.ext ?_) (hjmob _).2
    rw [(hjmob _).1, TwoHoleFilling.coe_handleMap_one]
    rw [coe_boundaryCircle_succ_succ, hc1, hρ2]
  -- what the genus glues
  have hrel : ∀ y y' : TwoHoleFilling.RoundAnn (8 * (s - TwoHoleFilling.focus)) × Circle,
      (∃ x x', genusGluing 1 2 x x' ∧ y = j x ∧ y' = j x') ↔ ∃ v t : Circle,
        (y = (TwoHoleFilling.handleMap hs hs2 (0, v), t) ∧
            y' = (TwoHoleFilling.handleMap hs hs2 (1, v), t)) ∨
          (y = (TwoHoleFilling.handleMap hs hs2 (1, v), t) ∧
            y' = (TwoHoleFilling.handleMap hs hs2 (0, v), t)) := by
    intro y y'
    constructor
    · rintro ⟨x, x', ⟨i, i', u, t, rfl, h⟩, rfl, rfl⟩
      rw [if_pos zero_le_one] at h
      obtain ⟨⟨k, hk⟩, rfl⟩ := h
      have := i.isLt
      have := i'.isLt
      rcases hk with ⟨hi, hi'⟩ | ⟨hi, hi'⟩
      · obtain rfl : i = (0 : Fin 2).succ.succ := Fin.ext (by simp; omega)
        obtain rfl : i' = (1 : Fin 2).succ.succ := Fin.ext (by simp; omega)
        exact ⟨u⁻¹, t, Or.inl ⟨hj0 u t, hj1 u⁻¹ t⟩⟩
      · obtain rfl : i = (1 : Fin 2).succ.succ := Fin.ext (by simp; omega)
        obtain rfl : i' = (0 : Fin 2).succ.succ := Fin.ext (by simp; omega)
        exact ⟨u, t, Or.inr ⟨hj1 u t, by rw [hj0, inv_inv]⟩⟩
    · rintro ⟨v, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨(boundaryCircle 2 (0 : Fin 2).succ.succ v⁻¹, t),
          (boundaryCircle 2 (1 : Fin 2).succ.succ v, t),
          ⟨_, (1 : Fin 2).succ.succ, v⁻¹, t, rfl, ?_⟩, by rw [hj0, inv_inv], (hj1 v t).symm⟩
        rw [if_pos zero_le_one, inv_inv]
        exact ⟨⟨0, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
      · refine ⟨(boundaryCircle 2 (1 : Fin 2).succ.succ v, t),
          (boundaryCircle 2 (0 : Fin 2).succ.succ v⁻¹, t),
          ⟨_, (0 : Fin 2).succ.succ, v, t, rfl, ?_⟩, (hj1 v t).symm, by rw [hj0, inv_inv]⟩
        rw [if_pos zero_le_one]
        exact ⟨⟨0, Or.inr ⟨rfl, rfl⟩⟩, rfl⟩
  constructor
  · rintro ⟨Y, tY, j', f, hj', hf, hker⟩
    obtain ⟨d, hd⟩ := hvia.exists_homeomorph hj'
    refine TwoHoleFilling.nonempty_homeomorph_threeTorus hs hs2
      (f := f ∘ d) (hf.comp d.isQuotientMap) fun y y' => ?_
    show f (d y) = f (d y') ↔ _
    rw [hker, ← hrel]
    refine or_congr d.injective.eq_iff (exists_congr fun x => exists_congr fun x' => ?_)
    rw [← hd x, ← hd x', d.injective.eq_iff, d.injective.eq_iff]
    exact Iff.rfl
  · rintro ⟨h⟩
    obtain ⟨X₀, tX₀, hX₀⟩ := exists_isSeifertManifold 1 0 []
    obtain ⟨Y, tY, j', f, hj', hf, hker⟩ := hX₀
    obtain ⟨d, hd⟩ := hvia.exists_homeomorph hj'
    obtain ⟨k⟩ := TwoHoleFilling.nonempty_homeomorph_threeTorus hs hs2
      (f := f ∘ d) (hf.comp d.isQuotientMap) fun y y' => by
        show f (d y) = f (d y') ↔ _
        rw [hker, ← hrel]
        refine or_congr d.injective.eq_iff (exists_congr fun x => exists_congr fun x' => ?_)
        rw [← hd x, ← hd x', d.injective.eq_iff, d.injective.eq_iff]
        exact Iff.rfl
    exact (IsSeifertManifold.iff_nonempty_homeomorph
      (⟨Y, tY, j', f, hj', hf, hker⟩ : IsSeifertManifold 1 0 [] X₀)).2 ⟨k.symm.trans h⟩

/-! ### A crosscap -/

/-- Value (a non-orientable base). `M(-1, 1; )`, the orientable circle bundle over the Möbius band,
is the twisted interval bundle over the Klein bottle: `[0, 1] × S¹ × S¹` with each point
`(1, v, t)` of one end identified with `(1, -v, t⁻¹)`, the other end being the boundary torus. -/
theorem IsSeifertManifold.exists_isQuotientMap_crosscap {X : Type*} [TopologicalSpace X]
    (h : IsSeifertManifold (-1) 1 [] X) :
    ∃ q : (unitInterval × Circle) × Circle → X, IsQuotientMap q ∧ ∀ x y, q x = q y ↔
      x = y ∨ (x.1.1 = 1 ∧ y = ((1, -x.1.2), x.2⁻¹)) := by
  obtain ⟨Y, tY, j', f, hj', hf, hker⟩ := h
  have hs : (0 : ℝ) < √(33 / 64) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (√(33 / 64) : ℝ) ^ 2 = 33 / 64 := Real.sq_sqrt (by norm_num)
  obtain ⟨j, hvia, hjmob⟩ : ∃ j : holedAnnulus 2 × Circle →
      TwoHoleFilling.RoundAnn (8 * (√(33 / 64) - TwoHoleFilling.focus)) × Circle,
      IsDehnFillingVia j (fun i : Fin 2 => boundaryTorus 2 (i.castLE (by omega)))
          (fun i => slopeCurve (boundaryCircle 2 (i.castLE (by omega)))
            (([] : List ℚ).getD i 0)) ∧
        ∀ x, ((j x).1 : ℂ) = TwoHoleFilling.mob TwoHoleFilling.focus (x.1 : ℂ) ∧
          (j x).2 = x.2 :=
    exists_twoHoleFilling hs hs2
  obtain ⟨d, hd⟩ := hvia.exists_homeomorph hj'
  have : CompactSpace (TwoHoleFilling.RoundAnn (8 * (√(33 / 64) - TwoHoleFilling.focus))) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : ℂ) _).diff isOpen_ball)
  let Φ : (unitInterval × Circle) × Circle ≃ₜ
      TwoHoleFilling.RoundAnn (8 * (√(33 / 64) - TwoHoleFilling.focus)) × Circle :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (TwoHoleFilling.handleMap hs hs2)
      ⟨TwoHoleFilling.handleMap_injective hs hs2, TwoHoleFilling.handleMap_surjective hs hs2⟩)
        (TwoHoleFilling.continuous_handleMap hs hs2)).prodCongr (Homeomorph.refl Circle)
  have hρ : ((1 / (4 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) = 1 / 8 := by norm_num
  have hc1 : holeCentre 2 1 = -((√(33 / 64) : ℝ) : ℂ) := by
    have hh : (1 / 2 + (1 / (4 * ((2 : ℕ) : ℝ))) ^ 2 : ℝ) = 33 / 64 := by norm_num
    have h : (2 * Real.pi * ((1 : Fin 2) : ℕ) / ((2 : ℕ) : ℝ) : ℝ) = Real.pi := by simp
    rw [holeCentre, hh, h, Circle.coe_exp, Complex.exp_pi_mul_I]
    ring
  have hj1 : ∀ u t : Circle, j (boundaryCircle 2 (1 : Fin 2).succ.succ u, t) = Φ ((1, u), t) :=
    fun u t => by
      refine Prod.ext (Subtype.ext ?_) (hjmob _).2
      rw [(hjmob _).1, coe_boundaryCircle_succ_succ, hc1, hρ]
      exact (TwoHoleFilling.coe_handleMap_one hs hs2 u).symm
  refine ⟨f ∘ d ∘ Φ, hf.comp (d.isQuotientMap.comp Φ.isQuotientMap), fun x y => ?_⟩
  show f (d (Φ x)) = f (d (Φ y)) ↔ _
  rw [hker]
  refine or_congr (d.injective.eq_iff.trans Φ.injective.eq_iff) ⟨?_, ?_⟩
  · rintro ⟨z, z', ⟨i, i', u, t, rfl, hglue⟩, h1, h2⟩
    rw [if_neg (by norm_num)] at hglue
    obtain ⟨hi, -, rfl⟩ := hglue
    have hi' : 3 ≤ (i : ℕ) := hi
    have hlt : (i : ℕ) < 4 := i.isLt
    obtain rfl : i = (1 : Fin 2).succ.succ := Fin.ext (by
      show (i : ℕ) = 3
      omega)
    obtain rfl : x = ((1, u), t) :=
      Φ.injective ((d.injective (h1.trans (hd _).symm)).trans (hj1 u t))
    obtain rfl : y = ((1, -u), t⁻¹) :=
      Φ.injective ((d.injective (h2.trans (hd _).symm)).trans (hj1 (-u) t⁻¹))
    exact ⟨rfl, rfl⟩
  · obtain ⟨⟨τ, u⟩, t⟩ := x
    rintro ⟨hτ, rfl⟩
    obtain rfl : τ = 1 := hτ
    refine ⟨(boundaryCircle 2 (1 : Fin 2).succ.succ u, t),
      (boundaryCircle 2 (1 : Fin 2).succ.succ (-u), t⁻¹),
      ⟨_, (1 : Fin 2).succ.succ, u, t, rfl, ?_⟩, ?_, ?_⟩
    · rw [if_neg (by norm_num)]
      exact ⟨le_rfl, rfl, rfl⟩
    · exact (congrArg d (hj1 u t)).symm.trans (hd _)
    · exact (congrArg d (hj1 (-u) t⁻¹)).symm.trans (hd _)

/-- Non-example. The three-sphere is not `M(1, 0; )`: the three-torus is not simply connected. -/
theorem not_isSeifertManifold_genus_one_sphere :
    ¬ IsSeifertManifold 1 0 [] (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  intro h
  obtain ⟨f⟩ := (isSeifertManifold_genus_one_iff _).1 h
  have h3 : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact Circle.not_simplyConnectedSpace_prod (Circle × Circle)
    ((Homeomorph.prodAssoc Circle Circle Circle).trans f).toHomotopyEquiv.simplyConnectedSpace

/-- Example. The complement of the trefoil `S(2, 3 | ∅)` is the interior of
`M(0, 1; 2/3, -1/2)`. -/
theorem exists_isSeifertManifold_trefoil_homeomorph :
    ∃ (X : Type) (_ : TopologicalSpace X),
      IsSeifertManifold 0 1 [2 / 3, -(1 / 2)] X ∧
        Nonempty (↥(Knot.seifertLink 2 3 ∅)ᶜ ≃ₜ ↥(TopManifold.boundary 3 X)ᶜ) := by
  have h := Knot.SeifertComplement.exists_isSeifertManifold_homeomorph 2 3 2 1
    (by norm_num) (by norm_num) (by decide)
  rw [show Int.gcd 2 3 = 1 by decide] at h
  simpa using h

/-- Property (existence with the gluing of the genus). For all data there is a space that is
`M(g, b; r)`, and the gluing it is a quotient by is, on the planar piece with `k` filled and `b`
free tori, an involution without fixed points of exactly the remaining tori, which reverses the
orientation of tori. -/
theorem exists_isSeifertManifold_and_genusGluing (g : ℤ) (b : ℕ) (r : List ℚ) :
    (∃ (X : Type) (_ : TopologicalSpace X), IsSeifertManifold g b r X) ∧
      (∀ x : holedAnnulus (b + (r.length - 2) + genusHoles g) × Circle,
        ¬ genusGluing g ((r.length - 2) + 2 + b) x x ∧
          ((∃ y, genusGluing g ((r.length - 2) + 2 + b) x y) ↔
            ∃ i : Fin (b + (r.length - 2) + genusHoles g + 2),
              (r.length - 2) + 2 + b ≤ (i : ℕ) ∧
                x ∈ boundaryTorus (b + (r.length - 2) + genusHoles g) i)) ∧
      ∀ (i i' k k' : Fin (b + (r.length - 2) + genusHoles g + 2))
        (u t v s u' t' v' s' : Circle),
        genusGluing g ((r.length - 2) + 2 + b) (boundaryCircle _ i u, t)
            (boundaryCircle _ i' v, s) →
          genusGluing g ((r.length - 2) + 2 + b) (boundaryCircle _ k u', t')
            (boundaryCircle _ k' v', s') →
          ∃ d e : ℤ, d * e = -1 ∧ v' / v = (u' / u) ^ d ∧ s' / s = (t' / t) ^ e :=
  ⟨exists_isSeifertManifold g b r,
    fun x => ⟨not_genusGluing_self x, exists_genusGluing_iff g _ (by omega) x⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h h' => genusGluing_orientation_reversing h h'⟩

end Manifold3
