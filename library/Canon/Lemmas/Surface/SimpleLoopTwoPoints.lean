/-
An injective loop in the plane does not wind in opposite directions around two points.
-/
import Canon.Lemmas.Surface.SimpleLoopDegree
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Embedded circles and two points of the plane

The winding numbers of an injective loop in the plane around two points off the loop differ by at
most one (`Surface.SimpleLoop.natAbs_degree_sub_degree_le_one`): the loop cannot wind once
counterclockwise around one point and once clockwise around the other, as a figure eight does.
The proof applies `Surface.SimpleLoop.natAbs_degree_directionFrom_zero_le_one` to the image of the
loop under the injective map `z ↦ (z - a) / (z - b)`, whose winding number around the origin is
the difference of the two winding numbers.

Consequently, in a space `Y` mapped injectively to the plane off two points `a` and `b`, the
elements of the fundamental group that are represented by an embedded circle have winding numbers
around `a` and `b` that differ by at most one.  In the plane without `-1` and `1`, the figure
eight `a * b⁻¹`, where `a` and `b` are represented by the round circles of radius one about `-1`
and about `1`, is therefore represented by no embedded circle
(`Surface.SimpleLoop.not_representsLoop_figure_eight`), although it is neither the identity nor
a proper power (`Surface.SimpleLoop.eq_one_of_figure_eight_eq_pow`).
-/

open Topology

namespace Surface.SimpleLoop

/-- The winding numbers of an injective loop in the plane around two points off the loop differ
by at most one. -/
theorem natAbs_degree_sub_degree_le_one (γ : C(Circle, ℂ)) (hγ : Function.Injective γ) {a b : ℂ}
    (ha : ∀ z, γ z ≠ a) (hb : ∀ z, γ z ≠ b) :
    (Circle.degree (Disc.directionFrom a γ ha) -
      Circle.degree (Disc.directionFrom b γ hb)).natAbs ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    simp
  have hsub : ∀ z, γ z - b ≠ 0 := fun z => sub_ne_zero.2 (hb z)
  let Γ : C(Circle, ℂ) := ⟨fun z => (γ z - a) / (γ z - b),
    Continuous.div (by fun_prop) (by fun_prop) hsub⟩
  have hΓ : ∀ z, Γ z = (γ z - a) / (γ z - b) := fun z => rfl
  have hΓ0 : ∀ z, Γ z ≠ 0 := fun z => div_ne_zero (sub_ne_zero.2 (ha z)) (hsub z)
  have hΓinj : Function.Injective Γ := by
    intro z w hzw
    rw [hΓ, hΓ, div_eq_div_iff (hsub z) (hsub w)] at hzw
    apply hγ
    have h1 : (γ z - γ w) * (a - b) = 0 := by linear_combination hzw
    rcases mul_eq_zero.1 h1 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) hab
  have hdir : Disc.directionFrom 0 Γ hΓ0 =
      ⟨fun z => Disc.directionFrom a γ ha z ^ (1 : ℤ) * Disc.directionFrom b γ hb z ^ (-1 : ℤ),
        ((continuous_zpow 1).comp (Disc.directionFrom a γ ha).continuous).mul
          ((continuous_zpow (-1)).comp (Disc.directionFrom b γ hb).continuous)⟩ := by
    ext z : 1
    apply Circle.ext
    rw [Disc.coe_directionFrom, sub_zero, hΓ]
    simp only [ContinuousMap.coe_mk, zpow_one, zpow_neg, Circle.coe_mul, Circle.coe_inv,
      Disc.coe_directionFrom]
    rw [norm_div, Complex.ofReal_div]
    have h1 : ((‖γ z - a‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (ha z)))
    have h2 : ((‖γ z - b‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hsub z))
    field_simp
  have hle := natAbs_degree_directionFrom_zero_le_one Γ hΓinj hΓ0
  rw [hdir, Circle.degree_zpow_mul_zpow] at hle
  have e : (1 : ℤ) * Circle.degree (Disc.directionFrom a γ ha) +
      (-1 : ℤ) * Circle.degree (Disc.directionFrom b γ hb) =
      Circle.degree (Disc.directionFrom a γ ha) - Circle.degree (Disc.directionFrom b γ hb) := by
    ring
  rwa [e] at hle

end Surface.SimpleLoop

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- Two closed curves represented by the same element of the fundamental group have the same
degree after composition with any map to the circle. -/
theorem RepresentsLoop.degree_comp_eq {x₀ : X} {g : FundamentalGroup X x₀} {γ γ' : C(Circle, X)}
    (h : RepresentsLoop g γ) (h' : RepresentsLoop g γ') (f : C(X, Circle)) :
    Circle.degree (f.comp γ) = Circle.degree (f.comp γ') := by
  have h1 := (Circle.representsLoop_iff _ _).1 (h.map f)
  have h2 := (Circle.representsLoop_iff _ _).1 (h'.map f)
  exact Multiplicative.ofAdd.injective (h1.symm.trans h2)

end FundamentalGroup

namespace Surface.SimpleLoop

variable {Y : Type*} [TopologicalSpace Y]

/-- Let `ι` map a space `Y` injectively to the plane off the points `a` and `b`.  If an element
of the fundamental group of `Y` is represented by an injective closed curve, then every closed
curve `ℓ` that it represents has winding numbers around `a` and `b` that differ by at most
one. -/
theorem natAbs_degree_sub_degree_le_one_of_representsLoop (ι : C(Y, ℂ))
    (hι : Function.Injective ι) {a b : ℂ} (ha : ∀ y, ι y ≠ a) (hb : ∀ y, ι y ≠ b) {x₀ : Y}
    {g : FundamentalGroup Y x₀} {γ ℓ : C(Circle, Y)} (hγ : Function.Injective γ)
    (hg : FundamentalGroup.RepresentsLoop g γ) (hℓ : FundamentalGroup.RepresentsLoop g ℓ) :
    (Circle.degree ((Disc.directionFrom a ι ha).comp ℓ) -
      Circle.degree ((Disc.directionFrom b ι hb).comp ℓ)).natAbs ≤ 1 := by
  rw [hℓ.degree_comp_eq hg, hℓ.degree_comp_eq hg]
  exact natAbs_degree_sub_degree_le_one (ι.comp γ) (hι.comp hγ) (fun z => ha (γ z))
    (fun z => hb (γ z))

/-- The winding number around a point `p` of the plane, as a homomorphism from the fundamental
group of a space `Y` that is mapped to the plane off `p` by `ι`: it is induced by the direction
map `y ↦ (ι y - p) / ‖ι y - p‖` to the circle. -/
noncomputable def windingHom (ι : C(Y, ℂ)) (p : ℂ) (hp : ∀ y, ι y ≠ p) (x₀ : Y) :
    FundamentalGroup Y x₀ →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (Disc.directionFrom p ι hp x₀)).toMonoidHom.comp
    (FundamentalGroup.map (Disc.directionFrom p ι hp) x₀)

/-- The winding number of an element of the fundamental group around `p` is the degree of the
direction map from `p` along any closed curve that the element represents. -/
theorem windingHom_eq_of_representsLoop (ι : C(Y, ℂ)) (p : ℂ) (hp : ∀ y, ι y ≠ p) {x₀ : Y}
    {g : FundamentalGroup Y x₀} {γ : C(Circle, Y)} (h : FundamentalGroup.RepresentsLoop g γ) :
    windingHom ι p hp x₀ g =
      Multiplicative.ofAdd (Circle.degree ((Disc.directionFrom p ι hp).comp γ)) :=
  (Circle.representsLoop_iff _ _).1 (h.map (Disc.directionFrom p ι hp))

/-- Along the round circle of radius one about `p`, run counterclockwise, the direction map
from `p` has degree one. -/
theorem degree_directionFrom_comp_of_eq_add (ι : C(Y, ℂ)) (p : ℂ) (hp : ∀ y, ι y ≠ p)
    {α : C(Circle, Y)} (hα : ∀ z, ι (α z) = z + p) :
    Circle.degree ((Disc.directionFrom p ι hp).comp α) = 1 := by
  have e : (Disc.directionFrom p ι hp).comp α = ContinuousMap.id Circle := by
    ext z : 1
    apply Circle.ext
    show (ι (α z) - p) / ‖ι (α z) - p‖ = z
    rw [hα, add_sub_cancel_right, Circle.norm_coe]
    simp
  rw [e, Circle.degree_id]

/-- Along a closed curve inside a closed round disc, the direction map from a point outside the
disc has degree zero. -/
theorem degree_directionFrom_comp_of_mem_closedBall (ι : C(Y, ℂ)) (p : ℂ) (hp : ∀ y, ι y ≠ p)
    {α : C(Circle, Y)} {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hα : ∀ z, ι (α z) ∈ Metric.closedBall c r)
    (hpc : p ∉ Metric.closedBall c r) :
    Circle.degree ((Disc.directionFrom p ι hp).comp α) = 0 := by
  rw [Circle.degree_eq_zero_iff_nullhomotopic]
  exact Disc.nullhomotopic_directionFrom_of_mem_closedBall (ι.comp α) hr hα hpc

/-- The plane without the two points `-1` and `1` is path-connected. -/
theorem pathConnectedSpace_twicePuncturedPlane :
    PathConnectedSpace {z : ℂ // z ≠ -1 ∧ z ≠ 1} := by
  have h : IsPathConnected ({-1, 1} : Set ℂ)ᶜ :=
    Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by simp only [Complex.rank_real_complex, Nat.one_lt_ofNat]) (Set.to_countable _)
  have e : ({-1, 1} : Set ℂ)ᶜ = {z : ℂ | z ≠ -1 ∧ z ≠ 1} := by
    ext z
    simp
  rw [e] at h
  exact isPathConnected_iff_pathConnectedSpace.1 h

/-- The round circle of radius one about `-1`, run counterclockwise, in the plane without `-1`
and `1`. -/
def leftCircle : C(Circle, {z : ℂ // z ≠ -1 ∧ z ≠ 1}) where
  toFun z := ⟨(z : ℂ) - 1, by
    intro h
    exact Circle.coe_ne_zero z (by linear_combination h), by
    intro h
    have h2 : (z : ℂ) = 2 := by linear_combination h
    have h3 := Circle.norm_coe z
    rw [h2] at h3
    norm_num at h3⟩
  continuous_toFun := by fun_prop

theorem coe_leftCircle (z : Circle) : (leftCircle z : ℂ) = z - 1 := rfl

/-- The round circle of radius one about `1`, run counterclockwise, in the plane without `-1`
and `1`. -/
def rightCircle : C(Circle, {z : ℂ // z ≠ -1 ∧ z ≠ 1}) where
  toFun z := ⟨(z : ℂ) + 1, by
    intro h
    have h2 : (z : ℂ) = -2 := by linear_combination h
    have h3 := Circle.norm_coe z
    rw [h2] at h3
    norm_num at h3, by
    intro h
    exact Circle.coe_ne_zero z (by linear_combination h)⟩
  continuous_toFun := by fun_prop

theorem coe_rightCircle (z : Circle) : (rightCircle z : ℂ) = z + 1 := rfl

/-- In the plane without `-1` and `1`, a closed curve that runs once counterclockwise around the
round circle of radius one about `-1` is an embedded circle. -/
theorem isEmbedding_of_coe_eq_sub_one {α : C(Circle, {z : ℂ // z ≠ -1 ∧ z ≠ 1})}
    (hα : ∀ z, (α z : ℂ) = z - 1) : IsEmbedding α := by
  refine (α.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
  have h1 := congrArg Subtype.val h
  rw [hα, hα] at h1
  exact Circle.ext (by linear_combination h1)

/-- An element represented by the round circle of radius one about `-1` is not the identity. -/
theorem ne_one_of_representsLoop_of_coe_eq_sub_one {x₀ : {z : ℂ // z ≠ -1 ∧ z ≠ 1}}
    {a : FundamentalGroup {z : ℂ // z ≠ -1 ∧ z ≠ 1} x₀}
    {α : C(Circle, {z : ℂ // z ≠ -1 ∧ z ≠ 1})} (hα : ∀ z, (α z : ℂ) = z - 1)
    (ha : FundamentalGroup.RepresentsLoop a α) : a ≠ 1 := by
  intro h1
  have h2 := windingHom_eq_of_representsLoop ⟨Subtype.val, continuous_subtype_val⟩ (-1)
    (fun y => y.2.1) ha
  rw [h1, map_one, degree_directionFrom_comp_of_eq_add _ _ _ (α := α) (fun z => by
    show (α z : ℂ) = z + -1
    rw [hα]; ring)] at h2
  exact absurd (Multiplicative.ofAdd.injective h2.symm) (by decide)

section FigureEight

variable {x₀ : {z : ℂ // z ≠ -1 ∧ z ≠ 1}} {a b : FundamentalGroup {z : ℂ // z ≠ -1 ∧ z ≠ 1} x₀}
  {α β : C(Circle, {z : ℂ // z ≠ -1 ∧ z ≠ 1})}

/-- In the plane without `-1` and `1`, let `a` and `b` be represented by the round circles of
radius one about `-1` and about `1`.  Then `a * b⁻¹`, the figure eight, has winding number `1`
around `-1`. -/
theorem windingHom_figure_eight_left (hα : ∀ z, (α z : ℂ) = z - 1) (hβ : ∀ z, (β z : ℂ) = z + 1)
    (ha : FundamentalGroup.RepresentsLoop a α) (hb : FundamentalGroup.RepresentsLoop b β) :
    windingHom ⟨Subtype.val, continuous_subtype_val⟩ (-1) (fun y => y.2.1) x₀ (a * b⁻¹) =
      Multiplicative.ofAdd 1 := by
  rw [map_mul, map_inv, windingHom_eq_of_representsLoop _ _ _ ha,
    windingHom_eq_of_representsLoop _ _ _ hb,
    degree_directionFrom_comp_of_eq_add _ _ _ (α := α) (fun z => by
      show (α z : ℂ) = z + -1
      rw [hα]; ring),
    degree_directionFrom_comp_of_mem_closedBall _ _ _ (α := β) (c := 1) zero_le_one (fun z => by
      show (β z : ℂ) ∈ Metric.closedBall 1 1
      rw [hβ, mem_closedBall_iff_norm, add_sub_cancel_right, Circle.norm_coe]) (by
      rw [mem_closedBall_iff_norm]
      norm_num)]
  rfl

/-- The figure eight `a * b⁻¹` has winding number `-1` around `1`. -/
theorem windingHom_figure_eight_right (hα : ∀ z, (α z : ℂ) = z - 1) (hβ : ∀ z, (β z : ℂ) = z + 1)
    (ha : FundamentalGroup.RepresentsLoop a α) (hb : FundamentalGroup.RepresentsLoop b β) :
    windingHom ⟨Subtype.val, continuous_subtype_val⟩ 1 (fun y => y.2.2) x₀ (a * b⁻¹) =
      Multiplicative.ofAdd (-1) := by
  rw [map_mul, map_inv, windingHom_eq_of_representsLoop _ _ _ ha,
    windingHom_eq_of_representsLoop _ _ _ hb,
    degree_directionFrom_comp_of_eq_add _ _ _ (α := β) (fun z => hβ z),
    degree_directionFrom_comp_of_mem_closedBall _ _ _ (α := α) (c := -1) zero_le_one (fun z => by
      show (α z : ℂ) ∈ Metric.closedBall (-1) 1
      rw [hα, mem_closedBall_iff_norm, sub_neg_eq_add, sub_add_cancel, Circle.norm_coe]) (by
      rw [mem_closedBall_iff_norm]
      norm_num)]
  rfl

/-- The figure eight `a * b⁻¹` is represented by no injective closed curve. -/
theorem not_representsLoop_figure_eight (hα : ∀ z, (α z : ℂ) = z - 1)
    (hβ : ∀ z, (β z : ℂ) = z + 1) (ha : FundamentalGroup.RepresentsLoop a α)
    (hb : FundamentalGroup.RepresentsLoop b β) {γ : C(Circle, {z : ℂ // z ≠ -1 ∧ z ≠ 1})}
    (hγ : Function.Injective γ) : ¬ FundamentalGroup.RepresentsLoop (a * b⁻¹) γ := by
  intro hg
  have h1 := windingHom_figure_eight_left hα hβ ha hb
  have h2 := windingHom_figure_eight_right hα hβ ha hb
  rw [windingHom_eq_of_representsLoop _ _ _ hg] at h1 h2
  have hle := natAbs_degree_sub_degree_le_one_of_representsLoop
    (⟨Subtype.val, continuous_subtype_val⟩ : C({z : ℂ // z ≠ -1 ∧ z ≠ 1}, ℂ))
    Subtype.val_injective (a := -1) (b := 1) (fun y => y.2.1) (fun y => y.2.2) hγ hg hg
  rw [Multiplicative.ofAdd.injective h1, Multiplicative.ofAdd.injective h2] at hle
  exact absurd hle (by decide)

/-- The figure eight `a * b⁻¹` is not the identity and is not a proper power. -/
theorem eq_one_of_figure_eight_eq_pow (hα : ∀ z, (α z : ℂ) = z - 1)
    (hβ : ∀ z, (β z : ℂ) = z + 1) (ha : FundamentalGroup.RepresentsLoop a α)
    (hb : FundamentalGroup.RepresentsLoop b β) (h : FundamentalGroup {z : ℂ // z ≠ -1 ∧ z ≠ 1} x₀)
    (k : ℕ) (hk : a * b⁻¹ = h ^ k) : k = 1 := by
  have h1 := windingHom_figure_eight_left hα hβ ha hb
  rw [hk, map_pow] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at h2
  have h3 : (k : ℤ) ∣ 1 := Dvd.intro _ h2
  have h4 := Int.natCast_dvd_natCast.1 (by simpa using h3 : (k : ℤ) ∣ ((1 : ℕ) : ℤ))
  exact Nat.dvd_one.1 h4

end FigureEight

end Surface.SimpleLoop
