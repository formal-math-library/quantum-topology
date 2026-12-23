/-
A pair of pants times the circle.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.CircleProductVolume
import Canon.Lemmas.Manifold3.ThickenedTorusEnds
import Canon.Lemmas.Manifold3.TwoHoleFilling
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.PlanarDomain
import Mathlib.Analysis.Convex.PathConnected

/-!
# A pair of pants times the circle

The pair of pants is the annulus `1 ≤ |z| ≤ 3` without the open disc of radius `1 / 2` about `2`.
Its product with the circle is a compact orientable 3-manifold with three boundary tori and
simplicial volume zero.  Filling the torus over the small circle along the curve `(2 + u / 2, 1)`,
which meets the fibre once, gives the annulus times the circle, that is, the product of a torus
and the interval.

* `Manifold3.PantsProduct.isTopologicalManifold`, `Manifold3.PantsProduct.boundary_eq`,
  `Manifold3.PantsProduct.connectedComponentIn_eq`: the manifold and its boundary tori.
* `Manifold3.PantsProduct.exists_rOrientation_simplicialVolume_eq_zero`: orientability and volume.
* `Manifold3.PantsProduct.isDehnFilling`: the filling.
-/

open Set Metric Topology TopManifold

namespace Manifold3.PantsProduct

noncomputable section

/-- The annulus `1 ≤ |z| ≤ 3`. -/
def annulus : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3}

/-- The pair of pants. -/
def pants : Set ℂ := {z | z ∈ annulus ∧ 1 / 2 ≤ ‖z - 2‖}

theorem isCompact_annulus : IsCompact annulus := by
  refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset ?_ fun z hz =>
    mem_closedBall_zero_iff.2 hz.2
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem isCompact_pants : IsCompact pants :=
  isCompact_annulus.inter_right (isClosed_le (continuous_const (y := (1 / 2 : ℝ)))
    ((continuous_id.sub continuous_const).norm : Continuous fun z : ℂ => ‖z - 2‖))

instance : CompactSpace pants := isCompact_iff_compactSpace.1 isCompact_pants

instance : CompactSpace annulus := isCompact_iff_compactSpace.1 isCompact_annulus

/-- The torus over the circle of centre `c` and radius `r`. -/
def torus (c : ℂ) (r : ℝ) : Set (pants × Circle) := {x | ‖(x.1 : ℂ) - c‖ = r}

theorem isClosed_torus (c : ℂ) (r : ℝ) : IsClosed (torus c r) :=
  isClosed_eq (by fun_prop) continuous_const

/-- The centres of the holes. -/
def centre : Fin 2 → ℂ := ![0, 2]

/-- The radii of the holes. -/
def radius : Fin 2 → ℝ := ![1, 1 / 2]

theorem mem_pants_iff (z : ℂ) :
    z ∈ pants ↔ ‖z - 0‖ ≤ 3 ∧ ∀ j, radius j ≤ ‖z - centre j‖ := by
  simp [pants, annulus, radius, centre, Fin.forall_fin_two]
  tauto

theorem hypotheses_roundHoles : (∀ j, 0 < radius j) ∧ (∀ j, ‖centre j - 0‖ + radius j < 3) ∧
    ∀ j k, j ≠ k → radius j + radius k < ‖centre j - centre k‖ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [radius, centre, Fin.forall_fin_two] <;> norm_num

theorem isTopologicalManifold : IsTopologicalManifold 3 (pants × Circle) :=
  isTopologicalManifold_prod_circle_of_roundHoles (by norm_num) hypotheses_roundHoles.1
    mem_pants_iff hypotheses_roundHoles.2.1 hypotheses_roundHoles.2.2

theorem boundary_eq :
    boundary 3 (pants × Circle) = torus 0 1 ∪ torus 0 3 ∪ torus 2 (1 / 2) := by
  rw [boundary_prod_circle_of_roundHoles (by norm_num) hypotheses_roundHoles.1
    mem_pants_iff hypotheses_roundHoles.2.1 hypotheses_roundHoles.2.2]
  ext x
  simp [torus, centre, radius, Fin.exists_fin_two]
  tauto

theorem norm_two : ‖(2 : ℂ)‖ = 2 := by simp

theorem norm_sub_two_ge (z : ℂ) : |‖z‖ - 2| ≤ ‖z - 2‖ := by
  simpa using abs_norm_sub_norm_le z 2

/-! ### The boundary tori -/

/-- The three circles are a torus each. -/
def torusHomeomorph (c : ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ u : Circle, c + r * (u : ℂ) ∈ pants) : torus c r ≃ₜ Circle × Circle where
  toFun x := (⟨((x.1.1 : ℂ) - c) / r, by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, x.2, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']⟩, x.1.2)
  invFun p := ⟨(⟨c + r * (p.1 : ℂ), h p.1⟩, p.2), by
    simp [torus, Real.norm_of_nonneg hr.le, Circle.norm_coe]⟩
  left_inv x := Subtype.ext (Prod.ext (Subtype.ext (by
    change c + r * (((x.1.1 : ℂ) - c) / r) = x.1.1
    field_simp [Complex.ofReal_ne_zero.2 hr.ne']
    ring)) rfl)
  right_inv p := Prod.ext (Subtype.ext (by
    change (c + r * (p.1 : ℂ) - c) / r = (p.1 : ℂ)
    field_simp [Complex.ofReal_ne_zero.2 hr.ne']
    ring)) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem circle_mem_pants_one (u : Circle) : (0 : ℂ) + (1 : ℝ) * (u : ℂ) ∈ pants := by
  have h := norm_sub_two_ge (u : ℂ)
  rw [Circle.norm_coe] at h
  norm_num at h
  refine ⟨⟨by simp [Circle.norm_coe], by simp [Circle.norm_coe]⟩, ?_⟩
  simp only [zero_add, Complex.ofReal_one, one_mul]
  linarith

theorem circle_mem_pants_three (u : Circle) : (0 : ℂ) + (3 : ℝ) * (u : ℂ) ∈ pants := by
  have h := norm_sub_two_ge ((3 : ℝ) * (u : ℂ))
  simp only [norm_mul, Circle.norm_coe, Complex.norm_real, mul_one] at h
  norm_num at h
  refine ⟨⟨by simp [Circle.norm_coe], by simp [Circle.norm_coe]⟩, ?_⟩
  simp only [zero_add, Complex.ofReal_ofNat]
  linarith

theorem circle_mem_pants_hole (u : Circle) : (2 : ℂ) + (1 / 2 : ℝ) * (u : ℂ) ∈ pants := by
  have hn : ‖((1 / 2 : ℝ) : ℂ) * (u : ℂ)‖ = 1 / 2 := by
    rw [norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num
  have h1 := norm_add_le (2 : ℂ) (((1 / 2 : ℝ) : ℂ) * (u : ℂ))
  have h2 := norm_sub_le_norm_add (2 : ℂ) (((1 / 2 : ℝ) : ℂ) * (u : ℂ))
  rw [norm_two, hn] at h1 h2
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [add_sub_cancel_left, hn]

theorem disjoint_torus :
    Disjoint (torus 0 1) (torus 0 3) ∧ Disjoint (torus 0 1) (torus 2 (1 / 2)) ∧
      Disjoint (torus 0 3) (torus 2 (1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [disjoint_left] <;> intro x h1 h2 <;>
    simp only [torus, mem_ofPred_eq, sub_zero] at h1 h2
  · linarith
  all_goals
    have h3 := abs_le.1 (norm_sub_two_ge (x.1 : ℂ))
    linarith

/-- A piece of a union of two disjoint closed pieces is a component when it is connected. -/
theorem connectedComponentIn_union_eq {X : Type} [TopologicalSpace X] {A C : Set X}
    (hA : IsClosed A) (hC : IsClosed C) (hd : Disjoint A C) (hconn : IsPreconnected A) {x : X}
    (hx : x ∈ A) : connectedComponentIn (A ∪ C) x = A := by
  refine Subset.antisymm ?_ (hconn.subset_connectedComponentIn hx subset_union_left)
  intro y hy
  by_contra hyA
  have hyC : y ∈ C := (connectedComponentIn_subset _ _ hy).resolve_left hyA
  obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn A C
    hA hC (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
    ⟨y, hy, hyC⟩
  exact Set.disjoint_left.1 hd hw hw'

theorem isPreconnected_torus (c : ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ u : Circle, c + r * (u : ℂ) ∈ pants) : IsPreconnected (torus c r) := by
  have : PreconnectedSpace (torus c r) :=
    (torusHomeomorph c hr h).symm.surjective.denseRange.preconnectedSpace
      (torusHomeomorph c hr h).symm.continuous
  exact isPreconnected_iff_preconnectedSpace.2 this

/-- The components of the boundary are the three tori. -/
theorem connectedComponentIn_eq :
    (∀ x ∈ torus 0 1, connectedComponentIn (boundary 3 (pants × Circle)) x = torus 0 1) ∧
    (∀ x ∈ torus 0 3, connectedComponentIn (boundary 3 (pants × Circle)) x = torus 0 3) ∧
    ∀ x ∈ torus 2 (1 / 2),
      connectedComponentIn (boundary 3 (pants × Circle)) x = torus 2 (1 / 2) := by
  obtain ⟨d13, d1h, d3h⟩ := disjoint_torus
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [boundary_eq, union_assoc]
    exact connectedComponentIn_union_eq (isClosed_torus _ _)
      ((isClosed_torus _ _).union (isClosed_torus _ _)) (d13.union_right d1h)
      (isPreconnected_torus 0 one_pos circle_mem_pants_one) hx
  · rw [boundary_eq, union_comm (torus 0 1) (torus 0 3), union_assoc]
    exact connectedComponentIn_union_eq (isClosed_torus _ _)
      ((isClosed_torus _ _).union (isClosed_torus _ _)) (d13.symm.union_right d3h)
      (isPreconnected_torus 0 three_pos circle_mem_pants_three) hx
  · rw [boundary_eq, union_comm]
    exact connectedComponentIn_union_eq (isClosed_torus _ _)
      ((isClosed_torus _ _).union (isClosed_torus _ _)) (d1h.symm.union_right d3h.symm)
      (isPreconnected_torus 2 (by norm_num) circle_mem_pants_hole) hx

/-- Every component of the boundary is a torus. -/
theorem nonempty_homeomorph_component (x : pants × Circle)
    (hx : x ∈ boundary 3 (pants × Circle)) :
    Nonempty (connectedComponentIn (boundary 3 (pants × Circle)) x ≃ₜ Circle × Circle) := by
  obtain ⟨c1, c3, ch⟩ := connectedComponentIn_eq
  rw [boundary_eq] at hx
  rcases hx with (hx | hx) | hx
  · rw [c1 x hx]
    exact ⟨torusHomeomorph 0 one_pos circle_mem_pants_one⟩
  · rw [c3 x hx]
    exact ⟨torusHomeomorph 0 three_pos circle_mem_pants_three⟩
  · rw [ch x hx]
    exact ⟨torusHomeomorph 2 (by norm_num) circle_mem_pants_hole⟩

/-- A pair of pants times the circle is not a torus times the interval: three boundary tori do not
go onto two. -/
theorem isEmpty_homeomorph_thickenedTorus :
    IsEmpty (pants × Circle ≃ₜ (Circle × Circle) × unitInterval) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨c1, c3, ch⟩ := connectedComponentIn_eq
  obtain ⟨d13, d1h, d3h⟩ := disjoint_torus
  let x₁ : pants × Circle := (⟨_, circle_mem_pants_one 1⟩, 1)
  let x₃ : pants × Circle := (⟨_, circle_mem_pants_three 1⟩, 1)
  let xh : pants × Circle := (⟨_, circle_mem_pants_hole 1⟩, 1)
  have m1 : x₁ ∈ torus 0 1 := by simp [x₁, torus]
  have m3 : x₃ ∈ torus 0 3 := by simp [x₃, torus]
  have mh : xh ∈ torus 2 (1 / 2) := by simp [xh, torus]
  have hmem : ∀ x ∈ boundary 3 (pants × Circle),
      e x ∈ boundary 3 ((Circle × Circle) × unitInterval) := fun x hx => by
    rw [← preimage_boundary e] at hx
    exact hx
  -- two of the three points go to the same end, so lie in one component
  have key : ∀ x ∈ boundary 3 (pants × Circle), ∀ y ∈ boundary 3 (pants × Circle),
      (e x).2 = (e y).2 → y ∈ connectedComponentIn (boundary 3 (pants × Circle)) x := by
    intro x hx y hy hxy
    have hends := hmem x hx
    rw [boundary_torus_prod_unitInterval] at hends
    have hc := ThickenedTorusEnds.connectedComponentIn_boundary_thickenedTorus (e x).1 hends
    have himg : e '' connectedComponentIn (boundary 3 (pants × Circle)) x =
        connectedComponentIn (boundary 3 ((Circle × Circle) × unitInterval)) (e x) := by
      have hxe : x ∈ e ⁻¹' boundary 3 ((Circle × Circle) × unitInterval) := hmem x hx
      rw [← preimage_boundary e, e.image_connectedComponentIn hxe,
        image_preimage_eq _ e.surjective]
    have hy' : e y ∈ e '' connectedComponentIn (boundary 3 (pants × Circle)) x := by
      rw [himg, show e x = ((e x).1, (e x).2) from rfl, hc]
      exact hxy.symm
    obtain ⟨y', hy', hyy⟩ := hy'
    rwa [← e.injective hyy]
  have b1 : x₁ ∈ boundary 3 (pants × Circle) := boundary_eq ▸ Or.inl (Or.inl m1)
  have b3 : x₃ ∈ boundary 3 (pants × Circle) := boundary_eq ▸ Or.inl (Or.inr m3)
  have bh : xh ∈ boundary 3 (pants × Circle) := boundary_eq ▸ Or.inr mh
  have e1 := hmem x₁ b1
  have e3 := hmem x₃ b3
  have eh := hmem xh bh
  rw [boundary_torus_prod_unitInterval] at e1 e3 eh
  have h13 : (e x₁).2 ≠ (e x₃).2 := fun h =>
    disjoint_left.1 d13 (c1 x₁ m1 ▸ key x₁ b1 x₃ b3 h) m3
  have h1h : (e x₁).2 ≠ (e xh).2 := fun h =>
    disjoint_left.1 d1h (c1 x₁ m1 ▸ key x₁ b1 xh bh h) mh
  have h3h : (e x₃).2 ≠ (e xh).2 := fun h =>
    disjoint_left.1 d3h (c3 x₃ m3 ▸ key x₃ b3 xh bh h) mh
  rcases e1 with e1 | e1 <;> rcases e3 with e3 | e3 <;> rcases eh with eh | eh <;>
    first
      | exact h13 (e1.trans e3.symm)
      | exact h1h (e1.trans eh.symm)
      | exact h3h (e3.trans eh.symm)

/-! ### The collar -/

/-- The radial coordinate after pushing into the round circles. -/
def radial (r : ℝ) : ℝ := min 3 (max (max 1 (min r (5 * r - 5))) (5 * r - 11))

/-- The distance from the centre of the hole after pushing into its circle. -/
def holeRadial (d : ℝ) : ℝ := max (1 / 2) (min d (5 * d - 5 / 2))

theorem radial_mem (r : ℝ) : 1 ≤ radial r ∧ radial r ≤ 3 := by
  simp [radial]

theorem radial_eq_self {r : ℝ} (h1 : 5 / 4 ≤ r) (h2 : r ≤ 11 / 4) : radial r = r := by
  unfold radial
  rw [min_eq_left (show r ≤ 5 * r - 5 by linarith), max_eq_right (show (1 : ℝ) ≤ r by linarith),
    max_eq_left (show 5 * r - 11 ≤ r by linarith), min_eq_right (show r ≤ 3 by linarith)]

theorem radial_of_le {r : ℝ} (h : r ≤ 6 / 5) : radial r = 1 := by
  unfold radial
  rw [max_eq_left (show min r (5 * r - 5) ≤ 1 from (min_le_right _ _).trans (by linarith)),
    max_eq_left (show 5 * r - 11 ≤ 1 by linarith), min_eq_right (by norm_num)]

theorem radial_of_ge {r : ℝ} (h : 14 / 5 ≤ r) : radial r = 3 := by
  unfold radial
  exact min_eq_left ((show (3 : ℝ) ≤ 5 * r - 11 by linarith).trans (le_max_right _ _))

theorem holeRadial_eq_self {d : ℝ} (h : 5 / 8 ≤ d) : holeRadial d = d := by
  unfold holeRadial
  rw [min_eq_left (show d ≤ 5 * d - 5 / 2 by linarith), max_eq_right (show 1 / 2 ≤ d by linarith)]

theorem holeRadial_of_le {d : ℝ} (h : d ≤ 3 / 5) : holeRadial d = 1 / 2 := by
  unfold holeRadial
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem holeRadial_le {d : ℝ} (h : d ≤ 5 / 8) : holeRadial d ≤ 5 / 8 :=
  max_le (by norm_num) ((min_le_left _ _).trans h)

/-- The straight homotopy pushing a neighbourhood of the three circles into them. -/
def push (z : ℂ) (u : ℝ) : ℂ :=
  z + ((u * (radial ‖z‖ - ‖z‖) / ‖z‖ : ℝ) : ℂ) * z +
    ((u * (holeRadial ‖z - 2‖ - ‖z - 2‖) / ‖z - 2‖ : ℝ) : ℂ) * (z - 2)

theorem norm_add_mul_div {w : ℂ} {r u ψ : ℝ} (hw : ‖w‖ = r) (hr : 0 < r) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hψ : 0 ≤ ψ) :
    ‖w + ((u * (ψ - r) / r : ℝ) : ℂ) * w‖ = (1 - u) * r + u * ψ := by
  have h1 : w + ((u * (ψ - r) / r : ℝ) : ℂ) * w = ((1 + u * (ψ - r) / r : ℝ) : ℂ) * w := by
    push_cast
    ring
  have h2 : 1 + u * (ψ - r) / r = ((1 - u) * r + u * ψ) / r := by
    field_simp
    ring
  rw [h1, norm_mul, hw, Complex.norm_real, h2, Real.norm_of_nonneg
    (div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hu1) hr.le) (mul_nonneg hu0 hψ)) hr.le)]
  field_simp

/-- Away from the hole the push is radial, and near it it is radial about the hole. -/
theorem push_eq (z : ℂ) (u : ℝ) :
    (5 / 8 ≤ ‖z - 2‖ ∧ push z u = z + ((u * (radial ‖z‖ - ‖z‖) / ‖z‖ : ℝ) : ℂ) * z) ∨
      (‖z - 2‖ < 5 / 8 ∧
        push z u = z + ((u * (holeRadial ‖z - 2‖ - ‖z - 2‖) / ‖z - 2‖ : ℝ) : ℂ) * (z - 2)) := by
  rcases le_or_gt (5 / 8) ‖z - 2‖ with h | h
  · refine Or.inl ⟨h, ?_⟩
    simp [push, holeRadial_eq_self h]
  · refine Or.inr ⟨h, ?_⟩
    have h3 := abs_le.1 (norm_sub_two_ge z)
    simp [push, radial_eq_self (r := ‖z‖) (by linarith) (by linarith)]

theorem push_mem {z : ℂ} (hz : z ∈ pants) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    push z u ∈ pants := by
  obtain ⟨⟨hz1, hz3⟩, hz2⟩ := hz
  rcases push_eq z u with ⟨hd, he⟩ | ⟨hd, he⟩ <;> rw [he]
  · have hr := norm_add_mul_div (u := u) (ψ := radial ‖z‖) rfl (lt_of_lt_of_le one_pos hz1)
      hu.1 hu.2 (zero_le_one.trans (radial_mem _).1)
    have hm := radial_mem ‖z‖
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hr]; nlinarith [hu.1, hu.2]
    · rw [hr]; nlinarith [hu.1, hu.2]
    · by_cases hid : radial ‖z‖ = ‖z‖
      · simpa [hid] using hz2
      · have hout : ‖z‖ < 5 / 4 ∨ 11 / 4 < ‖z‖ := by
          by_contra hcon
          rw [not_or, not_lt, not_lt] at hcon
          exact hid (radial_eq_self hcon.1 hcon.2)
        have h3 := abs_le.1 (norm_sub_two_ge (z + ((u * (radial ‖z‖ - ‖z‖) / ‖z‖ : ℝ) : ℂ) * z))
        rw [hr] at h3
        rcases hout with ho | ho
        · have : radial ‖z‖ ≤ 5 / 4 := by
            unfold radial
            exact (min_le_right _ _).trans (max_le (max_le (by norm_num)
              ((min_le_left _ _).trans ho.le)) (by linarith))
          nlinarith [hu.1, hu.2]
        · have : 11 / 4 ≤ radial ‖z‖ := by
            unfold radial
            exact le_min (by norm_num) (le_trans (by linarith) (le_max_right _ _))
          nlinarith [hu.1, hu.2]
  · have hχ : 1 / 2 ≤ holeRadial ‖z - 2‖ := le_max_left _ _
    have hr := norm_add_mul_div (w := z - 2) (u := u) (ψ := holeRadial ‖z - 2‖) rfl
      (lt_of_lt_of_le (by norm_num) hz2) hu.1 hu.2 (le_trans (by norm_num) hχ)
    rw [show z - 2 + ((u * (holeRadial ‖z - 2‖ - ‖z - 2‖) / ‖z - 2‖ : ℝ) : ℂ) * (z - 2) =
      z + ((u * (holeRadial ‖z - 2‖ - ‖z - 2‖) / ‖z - 2‖ : ℝ) : ℂ) * (z - 2) - 2 by ring] at hr
    have h3 := abs_le.1 (norm_sub_two_ge
      (z + ((u * (holeRadial ‖z - 2‖ - ‖z - 2‖) / ‖z - 2‖ : ℝ) : ℂ) * (z - 2)))
    have hle := holeRadial_le hd.le
    rw [hr] at h3
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith [hu.1, hu.2]
    · nlinarith [hu.1, hu.2]
    · rw [hr]; nlinarith [hu.1, hu.2]

theorem push_zero (z : ℂ) : push z 0 = z := by simp [push]

theorem push_one_mem_boundary {z : ℂ} (hz : z ∈ pants)
    (h : ‖z‖ ≤ 6 / 5 ∨ 14 / 5 ≤ ‖z‖ ∨ ‖z - 2‖ ≤ 3 / 5) :
    ‖push z 1‖ = 1 ∨ ‖push z 1‖ = 3 ∨ ‖push z 1 - 2‖ = 1 / 2 := by
  have h3 := abs_le.1 (norm_sub_two_ge z)
  rcases push_eq z 1 with ⟨hd, he⟩ | ⟨hd, he⟩ <;> rw [he]
  · have hr := norm_add_mul_div (u := 1) (ψ := radial ‖z‖) rfl
      (lt_of_lt_of_le one_pos hz.1.1) zero_le_one le_rfl (zero_le_one.trans (radial_mem _).1)
    simp only [sub_self, zero_mul, zero_add, one_mul] at hr ⊢
    rcases h with h | h | h
    · exact Or.inl (hr.trans (radial_of_le h))
    · exact Or.inr (Or.inl (hr.trans (radial_of_ge h)))
    · linarith
  · have hr := norm_add_mul_div (w := z - 2) (u := 1) (ψ := holeRadial ‖z - 2‖) rfl
      (lt_of_lt_of_le (by norm_num) hz.2) zero_le_one le_rfl
      (le_trans (by norm_num) (le_max_left _ _))
    simp only [sub_self, zero_mul, zero_add, one_mul] at hr ⊢
    rcases h with h | h | h
    · linarith
    · linarith
    · refine Or.inr (Or.inr ?_)
      rw [add_sub_right_comm, hr, holeRadial_of_le h]

theorem push_eq_self {z : ℂ}
    (h : ‖z‖ = 1 ∨ ‖z‖ = 3 ∨ ‖z - 2‖ = 1 / 2) (u : ℝ) : push z u = z := by
  have h3 := abs_le.1 (norm_sub_two_ge z)
  rcases push_eq z u with ⟨hd, he⟩ | ⟨hd, he⟩ <;> rw [he]
  · rcases h with h | h | h
    · simp [h, radial_of_le (show (1 : ℝ) ≤ 6 / 5 by norm_num)]
    · simp [h, radial_of_ge (show (14 : ℝ) / 5 ≤ 3 by norm_num)]
    · linarith
  · rcases h with h | h | h
    · linarith
    · linarith
    · rw [h, holeRadial_of_le (show (1 : ℝ) / 2 ≤ 3 / 5 by norm_num)]
      simp

/-- The interior of the pair of pants is connected. -/
theorem isPreconnected_interior :
    IsPreconnected {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 3 ∧ 1 / 2 < ‖z - 2‖} := by
  set W := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 3 ∧ 1 / 2 < ‖z - 2‖}
  let N : Set ℂ := (fun t : ℝ => -(t : ℂ)) '' Ioo 1 3
  have hN : IsPreconnected N := isPreconnected_Ioo.image _ (by fun_prop)
  have hNW : N ⊆ W := by
    rintro _ ⟨t, ⟨ht1, ht3⟩, rfl⟩
    have hn : ‖-(t : ℂ)‖ = t := by simp [abs_of_pos (by linarith : 0 < t)]
    have h2 : ‖-(t : ℂ) - 2‖ = t + 2 := by
      rw [show -(t : ℂ) - 2 = -((t + 2 : ℝ) : ℂ) by push_cast; ring, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [hn]; exact ht1, by rw [hn]; exact ht3, by rw [h2]; linarith⟩
  refine isPreconnected_of_forall (-2 : ℂ) fun z hz => ?_
  obtain ⟨σ, hσ, hσz⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Complex.arg z = σ * |Complex.arg z| := by
    rcases le_total 0 (Complex.arg z) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  let arc : ℝ → ℂ := fun φ => (‖z‖ : ℂ) * Complex.exp ((σ * φ : ℝ) * Complex.I)
  have hcos : ∀ φ, Real.cos (σ * φ) = Real.cos φ := fun φ => by
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have hsq : ∀ φ, ‖arc φ - 2‖ ^ 2 = ‖z‖ ^ 2 + 4 - 4 * ‖z‖ * Real.cos φ := fun φ => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [arc, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, hcos]
    have h1 := Real.sin_sq_add_cos_sq (σ * φ)
    rw [hcos] at h1
    linear_combination ‖z‖ ^ 2 * h1
  have hz0 : arc |Complex.arg z| = z := by
    change (‖z‖ : ℂ) * Complex.exp ((σ * |Complex.arg z| : ℝ) * Complex.I) = z
    rw [← hσz, Complex.norm_mul_exp_arg_mul_I]
  have hpi : arc Real.pi = -(‖z‖ : ℂ) := by
    rcases hσ with rfl | rfl <;> simp [arc, Complex.exp_neg, Complex.exp_pi_mul_I]
  refine ⟨arc '' Icc |Complex.arg z| Real.pi ∪ N, union_subset ?_ hNW,
    Or.inr ⟨2, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
    Or.inl ⟨_, left_mem_Icc.2 (Complex.abs_arg_le_pi z), hz0⟩, ?_⟩
  · rintro _ ⟨φ, ⟨hφ1, hφ2⟩, rfl⟩
    have hn : ‖arc φ‖ = ‖z‖ := by
      simp only [arc, norm_mul, Complex.norm_real, norm_norm, Complex.norm_exp_ofReal_mul_I,
        mul_one]
    have hcmp : Real.cos φ ≤ Real.cos |Complex.arg z| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hφ2 hφ1
    have h1 := hsq φ
    have h2 := hsq |Complex.arg z|
    rw [hz0] at h2
    have hle : ‖z - 2‖ ≤ ‖arc φ - 2‖ := by
      nlinarith [norm_nonneg (z - 2), norm_nonneg (arc φ - 2), norm_nonneg z]
    refine ⟨?_, ?_, hz.2.2.trans_le hle⟩
    · rw [hn]; exact hz.1
    · rw [hn]; exact hz.2.1
  · exact (isPreconnected_Icc.image _ (by fun_prop)).union (-(‖z‖ : ℂ))
      ⟨_, right_mem_Icc.2 (Complex.abs_arg_le_pi z), hpi⟩ ⟨‖z‖, ⟨hz.1, hz.2.1⟩, rfl⟩ hN

/-- The circles of the pair of pants. -/
def circles : Set pants :=
  {z | ‖(z : ℂ)‖ = 1 ∨ ‖(z : ℂ)‖ = 3 ∨ ‖(z : ℂ) - 2‖ = 1 / 2}

theorem boundary_eq_preimage : boundary 3 (pants × Circle) = Prod.fst ⁻¹' circles := by
  rw [boundary_eq]
  ext x
  simp [torus, circles, or_assoc]

/-- The pair of pants times the circle is a collared product with the circle. -/
theorem collared :
    CircleProduct.Collared circles (⟨-2, by simp [pants, annulus]; norm_num⟩ : pants) := by
  refine ⟨isTopologicalManifold, ?_, boundary_eq_preimage, ?_, ?_, ?_⟩
  · exact (isClosed_eq (by fun_prop) continuous_const).union
      ((isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq (by fun_prop) continuous_const))
  · simp [circles]
    norm_num
  · have himg : (Prod.fst ⁻¹' circles : Set (pants × Circle))ᶜ =
        (Subtype.val ⁻¹' {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 3 ∧ 1 / 2 < ‖z - 2‖}) ×ˢ univ := by
      ext x
      simp only [circles, mem_compl_iff, mem_preimage, mem_ofPred_eq, not_or, mem_prod, mem_univ,
        and_true]
      obtain ⟨⟨h1, h3⟩, h2⟩ := x.1.2
      exact ⟨fun h => ⟨h1.lt_of_ne (Ne.symm h.1), h3.lt_of_ne h.2.1, h2.lt_of_ne (Ne.symm h.2.2)⟩,
        fun h => ⟨h.1.ne', h.2.1.ne, h.2.2.ne'⟩⟩
    rw [himg]
    refine IsPreconnected.prod ?_ isPreconnected_univ
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2]
    · exact isPreconnected_interior
    · exact fun z hz => ⟨⟨hz.1.le, hz.2.1.le⟩, hz.2.2.le⟩
  · have hne : ∀ q : (pants × Circle) × unitInterval,
        ‖(q.1.1 : ℂ)‖ ≠ 0 ∧ ‖(q.1.1 : ℂ) - 2‖ ≠ 0 := fun q =>
      ⟨(lt_of_lt_of_le one_pos q.1.1.2.1.1).ne',
        (lt_of_lt_of_le (by norm_num) q.1.1.2.2).ne'⟩
    have hc : Continuous fun q : (pants × Circle) × unitInterval =>
        push (q.1.1 : ℂ) (q.2 : ℝ) := by
      have hrad : Continuous radial := by unfold radial; fun_prop
      have hhole : Continuous holeRadial := by unfold holeRadial; fun_prop
      unfold push
      refine Continuous.add (Continuous.add (by fun_prop) (Continuous.mul ?_ (by fun_prop)))
        (Continuous.mul ?_ (by fun_prop))
      · exact Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop)
          fun q => (hne q).1)
      · exact Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop)
          fun q => (hne q).2)
    refine ⟨{x | 6 / 5 ≤ ‖(x.1 : ℂ)‖ ∧ ‖(x.1 : ℂ)‖ ≤ 14 / 5 ∧ 3 / 5 ≤ ‖(x.1 : ℂ) - 2‖},
      ⟨fun q => (⟨push (q.1.1 : ℂ) (q.2 : ℝ), push_mem q.1.1.2 q.2.2⟩, q.1.2),
        (hc.subtype_mk _).prodMk (by fun_prop)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · have hc₁ : Continuous fun x : pants × Circle => ‖(x.1 : ℂ)‖ := by fun_prop
      have hc₂ : Continuous fun x : pants × Circle => ‖(x.1 : ℂ) - 2‖ := by fun_prop
      exact ((isClosed_le continuous_const hc₁).inter
        ((isClosed_le hc₁ continuous_const).inter
          (isClosed_le continuous_const hc₂))).isCompact
    · rw [disjoint_left]
      rintro x ⟨h1, h2, h3⟩ (h | h | h) <;> linarith
    · exact fun x => Prod.ext (Subtype.ext (push_zero _)) rfl
    · intro x hx
      refine push_one_mem_boundary x.1.2 ?_
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hx
      exact hx.imp le_of_lt fun h => h.imp le_of_lt le_of_lt
    · intro x hx t
      simp only [circles, mem_ofPred_eq, ContinuousMap.coe_mk]
      rw [push_eq_self hx]
      exact hx

/-- The interior embeds openly in space as a body of revolution. -/
theorem exists_isOpenEmbedding_interior :
    ∃ g : ↥(manifoldBoundary 3 (pants × Circle))ᶜ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding g := by
  let g : ↥(manifoldBoundary 3 (pants × Circle))ᶜ → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[(4 + (p.1.1 : ℂ).re) * (p.1.2 : ℂ).re, (4 + (p.1.1 : ℂ).re) * (p.1.2 : ℂ).im,
      (p.1.1 : ℂ).im]
  have hcont : Continuous g := by fun_prop
  have hpos : ∀ z : pants, 0 < 4 + (z : ℂ).re := fun z => by
    have h := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans z.2.1.2)
    linarith
  have hinj : Function.Injective g := by
    rintro ⟨⟨z, w⟩, hp⟩ ⟨⟨z', w'⟩, hp'⟩ h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp [g] at h0 h1 h2
    have hw : ((4 + (z : ℂ).re : ℝ) : ℂ) * w = ((4 + (z' : ℂ).re : ℝ) : ℂ) * w' :=
      Complex.ext (by simpa using h0) (by simpa using h1)
    have hn := congrArg norm hw
    simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (hpos z), abs_of_pos (hpos z')] at hn
    have hww : w = w' := by
      rw [hn] at hw
      exact Circle.ext (mul_left_cancel₀ (by exact_mod_cast (hpos z').ne') hw)
    have hzz : z = z' := Subtype.ext (Complex.ext (by linarith) h2)
    simp [hzz, hww]
  refine ⟨g, IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    (Brouwer.isOpenMap_of_continuous_of_injective rfl (ι := id) continuous_id
      Function.injective_id (fun x => ?_)
      (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ q⟩) hcont hinj)⟩
  rcases isTopologicalManifold.exists_chart (x : pants × Circle) with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ⟩
  · exact ⟨Φ.subtypeRestr (s := ⟨_, collared.isClosed_boundary.isOpen_compl⟩) ⟨x⟩,
      by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hΦ⟩
  · exact absurd ⟨Φ, hΦ⟩ x.2

/-- **The pair of pants times the circle is orientable, with simplicial volume zero.** -/
theorem exists_rOrientation_simplicialVolume_eq_zero :
    ∃ μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 (pants × Circle))ᶜ, simplicialVolume μ = 0 := by
  obtain ⟨g, hg⟩ := exists_isOpenEmbedding_interior
  obtain ⟨ν⟩ := ROrientation.nonempty_euclideanSpace ℤ 3
  obtain ⟨μ, -⟩ := ROrientation.exists_map_eq g hg ν
  exact ⟨μ, collared.simplicialVolume_eq_zero (Homeomorph.refl _) μ⟩

/-! ### The filling -/

/-- The product of a torus and the interval is the annulus times the circle. -/
theorem nonempty_homeomorph_annulus_prod_circle :
    Nonempty ((Circle × Circle) × unitInterval ≃ₜ annulus × Circle) := by
  have hn : ∀ p : (Circle × Circle) × unitInterval,
      ‖((1 + 2 * (p.2 : ℝ) : ℝ) : ℂ) * (p.1.1 : ℂ)‖ = 1 + 2 * (p.2 : ℝ) := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [p.2.2.1])]
  let f : (Circle × Circle) × unitInterval → annulus × Circle := fun p =>
    (⟨((1 + 2 * (p.2 : ℝ) : ℝ) : ℂ) * (p.1.1 : ℂ), by
      constructor <;> rw [hn] <;> linarith [p.2.2.1, p.2.2.2]⟩, p.1.2)
  have hc : Continuous f := by fun_prop
  have hinj : Function.Injective f := by
    rintro ⟨⟨z, w⟩, t⟩ ⟨⟨z', w'⟩, t'⟩ h
    have h1 := congrArg (fun q : annulus × Circle => (q.1 : ℂ)) h
    have h2 : w = w' := congrArg Prod.snd h
    have h3 := congrArg norm h1
    simp only [f] at h1 h3
    rw [hn ((z, w), t), hn ((z', w'), t')] at h3
    have ht : t = t' := Subtype.ext (by linarith)
    rw [ht] at h1
    have hz : z = z' := Circle.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (by linarith [t'.2.1])) h1)
    rw [hz, h2, ht]
  refine ⟨(hc.isClosedEmbedding hinj).isEmbedding.toHomeomorphOfSurjective ?_⟩
  rintro ⟨⟨z, h1, h3⟩, w⟩
  have hz : z ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
  refine ⟨((⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩, w),
    ⟨(‖z‖ - 1) / 2, by linarith, by linarith⟩), ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
  · refine Prod.ext (Subtype.ext ?_) rfl
    change ((1 + 2 * ((‖z‖ - 1) / 2) : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) = z
    have hz' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    push_cast
    field_simp
    ring

/-- The slope `u ↦ (2 + u / 2, 1)` on the torus over the small circle. -/
def slope (u : Circle) : pants × Circle :=
  (⟨2 + (1 / 2 : ℝ) * (u : ℂ), circle_mem_pants_hole u⟩, 1)

/-- Filling the torus over the small circle along `slope` gives a torus times the interval. -/
theorem isDehnFilling :
    IsDehnFilling (pants × Circle) (fun _ : Unit => torus 2 (1 / 2)) (fun _ => slope)
      (↥(torus 0 1) × unitInterval) := by
  have hhole : torus 2 (1 / 2) = {x : pants × Circle | ‖(x.1 : ℂ) - 2‖ = 1 / 2} := rfl
  let φ : pants → annulus := fun z => ⟨z, z.2.1⟩
  have hn : ∀ w : closedBall (0 : ℂ) 1,
      ‖((1 / 2 : ℝ) : ℂ) * (w : ℂ)‖ ≤ 1 / 2 := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 w.2]
  let γ : Unit → closedBall (0 : ℂ) 1 → annulus := fun _ w =>
    ⟨2 + (1 / 2 : ℝ) * (w : ℂ), by
      have h1 := norm_add_le (2 : ℂ) (((1 / 2 : ℝ) : ℂ) * (w : ℂ))
      have h2 := norm_sub_le_norm_add (2 : ℂ) (((1 / 2 : ℝ) : ℂ) * (w : ℂ))
      rw [norm_two] at h1 h2
      exact ⟨by linarith [hn w], by linarith [hn w]⟩⟩
  have hγ : ∀ (w : closedBall (0 : ℂ) 1), (γ () w : ℂ) - 2 = ((1 / 2 : ℝ) : ℂ) * (w : ℂ) :=
    fun w => add_sub_cancel_left _ _
  have hglue := isDehnFillingGluing_prodMap (B := pants) (Z := annulus) (φ := φ) (γ := γ)
    (C := fun _ => {z : pants | ‖(z : ℂ) - 2‖ = 1 / 2})
    (c := fun _ u => ⟨2 + (1 / 2 : ℝ) * (u : ℂ), circle_mem_pants_hole u⟩) (by fun_prop)
    (fun z z' h => Subtype.ext (congrArg (fun q : annulus => (q : ℂ)) h)) (fun _ => by fun_prop)
    ?_ (fun i k h => absurd rfl h) ?_ ?_ ?_ fun i u => rfl
  · obtain ⟨e⟩ := nonempty_homeomorph_annulus_prod_circle
    let e₁ := (torusHomeomorph 0 one_pos circle_mem_pants_one).prodCongr
      (Homeomorph.refl unitInterval)
    have hfill : IsDehnFilling (pants × Circle) (fun _ : Unit => torus 2 (1 / 2))
        (fun _ => slope) (annulus × Circle) := by
      refine ⟨isTopologicalManifold, fun _ => ?_, _, _, hglue⟩
      refine ⟨slope 1, ?_, (connectedComponentIn_eq.2.2 _ ?_).symm⟩
      · rw [boundary_eq]
        exact Or.inr (by simp [slope, torus])
      · simp [slope, torus]
    exact hfill.of_homeomorph_right (e₁.trans e).symm
  · intro i w w' h
    have h1 := congrArg (fun q : annulus => (q : ℂ) - 2) h
    simp only [γ, add_sub_cancel_left] at h1
    exact Subtype.ext (mul_left_cancel₀ (by norm_num) h1)
  · refine eq_univ_of_forall fun z => ?_
    rcases le_total (1 / 2) ‖(z : ℂ) - 2‖ with h | h
    · exact Or.inl ⟨⟨z, z.2, h⟩, rfl⟩
    · refine Or.inr (mem_iUnion.2 ⟨(), ⟨2 * ((z : ℂ) - 2), ?_⟩, Subtype.ext ?_⟩)
      · rw [mem_closedBall_zero_iff, norm_mul, norm_two]
        linarith
      · change 2 + ((1 / 2 : ℝ) : ℂ) * (2 * ((z : ℂ) - 2)) = z
        push_cast
        ring
  · intro i
    ext z
    constructor
    · rintro ⟨⟨p, rfl⟩, ⟨w, hw⟩⟩
      refine ⟨p, le_antisymm ?_ p.2.2, rfl⟩
      have h1 := congrArg (fun q : annulus => ‖(q : ℂ) - 2‖) hw
      simp only [hγ] at h1
      change ‖(p : ℂ) - 2‖ ≤ 1 / 2
      exact h1.ge.trans (hn w) |>.trans' le_rfl
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, rfl⟩, ⟨2 * ((p : ℂ) - 2), ?_⟩, Subtype.ext ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, norm_two, show ‖(p : ℂ) - 2‖ = 1 / 2 from hp]
        norm_num
      · change 2 + ((1 / 2 : ℝ) : ℂ) * (2 * ((p : ℂ) - 2)) = (p : ℂ)
        push_cast
        ring
  · intro i
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨(γ () w : ℂ), (γ () w).2, ?_⟩, ?_, rfl⟩
      · rw [hγ, norm_mul, show ‖(w : ℂ)‖ = 1 from hw, mul_one, Complex.norm_real]
        norm_num
      · change ‖(γ () w : ℂ) - 2‖ = 1 / 2
        rw [hγ, norm_mul, show ‖(w : ℂ)‖ = 1 from hw, mul_one, Complex.norm_real]
        norm_num
    · rintro ⟨p, hp, rfl⟩
      have hp2 : ‖2 * ((p : ℂ) - 2)‖ = 1 := by
        rw [norm_mul, norm_two, show ‖(p : ℂ) - 2‖ = 1 / 2 from hp]
        norm_num
      refine ⟨⟨2 * ((p : ℂ) - 2), mem_closedBall_zero_iff.2 hp2.le⟩, hp2, Subtype.ext ?_⟩
      change 2 + ((1 / 2 : ℝ) : ℂ) * (2 * ((p : ℂ) - 2)) = (p : ℂ)
      push_cast
      ring

end

end Manifold3.PantsProduct
