/-
Isotopies and non-isotopies between the example links in the thickened sphere and torus.
-/
import Canon.Lemmas.Virtual.ExampleShadows
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.SphereCurve

/-!
# Isotopy of the example links

A continuous family of `2π`-periodic curves on the unit circle has a continuous angle function,
whose increment over a period does not depend on the member of the family
(`Virtual.Witnesses.exists_lift_winding`); in particular the curves `t ↦ e^{iat}` and
`t ↦ e^{ibt}` belong to one family only if `a = b` (`Virtual.Witnesses.winding_eq_of_family`).

Hence the winding number of a component of a link in the thickened torus around the first circle
factor does not change under isotopy.  Hence the meridian knot is not isotopic to the longitude
knot, nor to its own reverse, nor to a small circle which bounds a disc or to its image under a
map of the torus, and no isotopy of the virtual Hopf link exchanges its two components.  In the
other direction, the equator of the sphere at level one half is isotopic to the equator at level
one third, and two copies of the equator at different levels are isotopic to two circles of
latitude at different heights (`Virtual.Witnesses.isotopic_stackedS2_spreadS2`).

The last section pushes links of a thickened manifold `M × [0, 1]` away from the boundary:
`Virtual.Witnesses.squeezeLink` applies `(x, z) ↦ (x, a + (1 - 2a) z)` to a link, and
`Virtual.Witnesses.exists_interior_family` turns an isotopy between two links in the interior into
an isotopy through links in the interior.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Virtual.Witnesses

attribute [local instance] fact_finrank_three finrank_real_complex_fact'

/-! ### Winding numbers along a family of closed curves -/

/-- A continuous family `F (u, t)` of closed curves on the circle (each of period `2π` in `t`)
lifts to a continuous real angle `θ (u, t)`, and the increment of the angle over one period is
the same multiple `2πk` of `2π` for every member of the family: the winding number `k` is
constant along the family. -/
theorem exists_lift_winding {F : ℝ × ℝ → Circle} (hF : Continuous F)
    (hper : ∀ u t, F (u, t + 2 * Real.pi) = F (u, t)) :
    ∃ (θ : ℝ × ℝ → ℝ) (k : ℤ), Continuous θ ∧ (∀ p, Circle.exp (θ p) = F p) ∧
      ∀ u t, θ (u, t + 2 * Real.pi) = θ (u, t) + k * (2 * Real.pi) := by
  have hcov := Circle.isCoveringMap_exp
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (F (0, 0))
  obtain ⟨θ, ⟨hθ0, hθ⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (⟨F, hF⟩ : C(ℝ × ℝ, Circle)) (0, 0) e₀ he₀
  have hθ' : ∀ p, Circle.exp (θ p) = F p := fun p => congrFun hθ p
  -- the shifted lift
  have h1 : Circle.exp (θ (0, 0 + 2 * Real.pi)) = Circle.exp (θ (0, 0)) := by
    rw [hθ', hθ', hper]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
  refine ⟨θ, k, θ.continuous, hθ', ?_⟩
  have hc1 : Continuous fun p : ℝ × ℝ => θ (p.1, p.2 + 2 * Real.pi) :=
    θ.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  have hc2 : Continuous fun p : ℝ × ℝ => θ p + k * (2 * Real.pi) :=
    θ.continuous.add continuous_const
  have key := hcov.eq_of_comp_eq hc1 hc2 (by
    funext p
    simp only [Function.comp_apply]
    rw [hθ', hper, Circle.exp_add, hθ']
    have : Circle.exp ((k : ℝ) * (2 * Real.pi)) = 1 := Circle.exp_eq_one.2 ⟨k, rfl⟩
    rw [this, mul_one]) (0, 0) (by simpa using hk)
  intro u t
  exact congrFun key (u, t)

/-- In a continuous family of closed curves on the circle, if one member has the continuous angle
function `f`, which increases by `2πa` over a period, and another has the continuous angle
function `g`, which increases by `2πb` over a period, then `a = b`: the winding number is an
invariant of homotopy of closed curves. -/
theorem winding_eq_of_family_of_lifts {F : ℝ × ℝ → Circle} (hF : Continuous F)
    (hper : ∀ u t, F (u, t + 2 * Real.pi) = F (u, t)) {u₀ u₁ : ℝ} {f g : ℝ → ℝ} {a b : ℤ}
    (hf : Continuous f) (hg : Continuous g)
    (hfa : f (2 * Real.pi) = f 0 + a * (2 * Real.pi))
    (hgb : g (2 * Real.pi) = g 0 + b * (2 * Real.pi))
    (h0 : ∀ t, F (u₀, t) = Circle.exp (f t)) (h1 : ∀ t, F (u₁, t) = Circle.exp (g t)) :
    a = b := by
  obtain ⟨θ, k, hθc, hθ, hk⟩ := exists_lift_winding hF hper
  have hcov := Circle.isCoveringMap_exp
  have aux : ∀ (u : ℝ) (φ : ℝ → ℝ) (c : ℤ), Continuous φ →
      φ (2 * Real.pi) = φ 0 + c * (2 * Real.pi) → (∀ t, F (u, t) = Circle.exp (φ t)) → c = k := by
    intro u φ c hφ hφc hc
    have hc1 : Continuous fun t : ℝ => θ (u, t) :=
      hθc.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous fun t : ℝ => φ t + (θ (u, 0) - φ 0) := hφ.add continuous_const
    have h00 : Circle.exp (θ (u, 0) - φ 0) = 1 := by
      rw [Circle.exp_sub, hθ, hc, div_self']
    have key := hcov.eq_of_comp_eq hc1 hc2 (by
      funext t
      simp only [Function.comp_apply]
      rw [hθ, hc, Circle.exp_add, h00, mul_one]) 0 (by simp)
    have h2 : θ (u, 0 + 2 * Real.pi) = φ (0 + 2 * Real.pi) + (θ (u, 0) - φ 0) :=
      congrFun key (0 + 2 * Real.pi)
    rw [hk, zero_add, hφc] at h2
    have h3 : ((k : ℝ) - c) * (2 * Real.pi) = 0 := by linarith
    have h4 : (k : ℝ) - c = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exact absurd h (by positivity)
    have h5 : (c : ℝ) = k := by linarith
    exact_mod_cast h5
  rw [aux u₀ f a hf hfa h0, aux u₁ g b hg hgb h1]

/-- In a continuous family of closed curves on the circle, if one member is `t ↦ e^{iat}` and
another is `t ↦ e^{ibt}` for integers `a`, `b`, then `a = b`. -/
theorem winding_eq_of_family {F : ℝ × ℝ → Circle} (hF : Continuous F)
    (hper : ∀ u t, F (u, t + 2 * Real.pi) = F (u, t)) {u₀ u₁ : ℝ} {a b : ℤ}
    (h0 : ∀ t, F (u₀, t) = Circle.exp (a * t)) (h1 : ∀ t, F (u₁, t) = Circle.exp (b * t)) :
    a = b :=
  winding_eq_of_family_of_lifts hF hper (f := fun t => a * t) (g := fun t => b * t)
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id) (by ring) (by ring)
    h0 h1

/-! ### Isotopies and non-isotopies of the example links -/

/-- If two links in the thickened torus are isotopic, and the first coordinate of the `i`-th
component has a continuous angle function which increases by `2πa` over a period in the first
link and by `2πb` in the second, then `a = b`. -/
theorem winding_fst_eq_of_isotopic_of_lifts {n : ℕ}
    {L L' : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) n}
    (h : L.IsotopicB L') (i : Fin n) {f g : ℝ → ℝ} {a b : ℤ} (hf : Continuous f)
    (hg : Continuous g) (hfa : f (2 * Real.pi) = f 0 + a * (2 * Real.pi))
    (hgb : g (2 * Real.pi) = g 0 + b * (2 * Real.pi))
    (ha : ∀ t, (L i t).1.1 = Circle.exp (f t)) (hb : ∀ t, (L' i t).1.1 = Circle.exp (g t)) :
    a = b := by
  obtain ⟨F, hF, h0, h1⟩ := h
  have hc : Continuous fun p : ℝ × ℝ => (F p.1 i p.2).1.1 :=
    continuous_fst.comp (continuous_fst.comp (hF i).continuous)
  refine winding_eq_of_family_of_lifts (F := fun p => (F p.1 i p.2).1.1) hc (fun u t => ?_)
    (u₀ := 0) (u₁ := 1) hf hg hfa hgb (fun t => ?_) (fun t => ?_)
  · exact congrArg (fun x : (Circle × Circle) × unitInterval => x.1.1) ((F u).periodic i t)
  · simp only
    rw [h0]
    exact ha t
  · simp only
    rw [h1]
    exact hb t

/-- If two links in the thickened torus are isotopic, and the `i`-th component winds `a` times
around the first circle factor in the first link and `b` times in the second, then `a = b`. -/
theorem winding_fst_eq_of_isotopic {n : ℕ}
    {L L' : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) n}
    (h : L.IsotopicB L') (i : Fin n) {a b : ℤ} (ha : ∀ t, (L i t).1.1 = Circle.exp (a * t))
    (hb : ∀ t, (L' i t).1.1 = Circle.exp (b * t)) : a = b :=
  winding_fst_eq_of_isotopic_of_lifts h i (f := fun t => a * t) (g := fun t => b * t)
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id) (by ring) (by ring)
    ha hb

/-- The meridian knot of the thickened torus is not isotopic to the longitude knot. -/
theorem not_equivalent_torusMeridianLink_torusLongitudeLink :
    ¬ torusMeridianLink.Equivalent torusLongitudeLink := by
  intro h
  have h' := Knot.Link.equivalent_iff_isotopic.1 h
  have := winding_fst_eq_of_isotopic h' 0 (a := 1) (b := 0)
    (fun t => by
      change Circle.exp t = Circle.exp (((1 : ℤ) : ℝ) * t)
      simp)
    (fun t => by
      change (1 : Circle) = Circle.exp (((0 : ℤ) : ℝ) * t)
      simp)
  exact one_ne_zero this

/-- The meridian knot of the thickened torus is not isotopic to its reverse. -/
theorem not_equivalent_torusMeridianLink_reverse :
    ¬ torusMeridianLink.Equivalent torusMeridianLink.reverse := by
  intro h
  have h' := Knot.Link.equivalent_iff_isotopic.1 h
  have := winding_fst_eq_of_isotopic h' 0 (a := 1) (b := -1)
    (fun t => by
      change Circle.exp t = Circle.exp (((1 : ℤ) : ℝ) * t)
      simp)
    (fun t => by
      change Circle.exp (-t) = Circle.exp (((-1 : ℤ) : ℝ) * t)
      simp)
  norm_num at this

/-- The small circle of the thickened torus, which bounds a disc, is not isotopic to the
meridian. -/
theorem not_equivalent_smallCircleLink_torusMeridianLink :
    ¬ smallCircleLink.Equivalent torusMeridianLink := by
  intro h
  have h' := Knot.Link.equivalent_iff_isotopic.1 h
  have := winding_fst_eq_of_isotopic_of_lifts h' 0 (f := Real.cos) (g := id) (a := 0) (b := 1)
    Real.continuous_cos continuous_id (by simp) (by simp) (fun t => rfl) (fun t => rfl)
  exact zero_ne_one this

/-- A knot of the thickened torus which lies over the image of the small circle under a
continuous map `f` of the torus to itself is not isotopic to the meridian: the small circle is
the image of a closed curve of the plane, and the first coordinate of `f` on the plane has a
continuous angle function, so the knot winds zero times around the first circle factor. -/
theorem not_equivalent_torusMeridianLink_of_map {f : Circle × Circle → Circle × Circle}
    (hf : Continuous f)
    {L : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 1}
    (hL : ∀ t, (L 0 t).1 = f (torusSmallCircle t)) : ¬ torusMeridianLink.Equivalent L := by
  intro h
  have h' := Knot.Link.equivalent_iff_isotopic.1 h
  have hcov := Circle.isCoveringMap_exp
  have hG : Continuous fun p : ℝ × ℝ => (f (Circle.exp p.1, Circle.exp p.2)).1 :=
    continuous_fst.comp (hf.comp ((Circle.exp.continuous.comp continuous_fst).prodMk
      (Circle.exp.continuous.comp continuous_snd)))
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (Circle.exp 0, Circle.exp 0)).1
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    (⟨fun p : ℝ × ℝ => (f (Circle.exp p.1, Circle.exp p.2)).1, hG⟩ : C(ℝ × ℝ, Circle)) (0, 0) e₀
    he₀
  have hθ' : ∀ p : ℝ × ℝ, Circle.exp (θ p) = (f (Circle.exp p.1, Circle.exp p.2)).1 :=
    fun p => congrFun hθ p
  have hc : Continuous fun t : ℝ => θ (Real.cos t, Real.sin t) :=
    θ.continuous.comp (Real.continuous_cos.prodMk Real.continuous_sin)
  have := winding_fst_eq_of_isotopic_of_lifts h' 0 (f := id)
    (g := fun t => θ (Real.cos t, Real.sin t)) (a := 1) (b := 0) continuous_id hc (by simp)
    (by simp) (fun t => rfl) (fun t => by rw [hL, hθ']; rfl)
  exact one_ne_zero this

/-- A continuous function of period `2π` takes the same value at two different points of
`[0, 2π)`. -/
theorem exists_lt_eq_of_periodic {φ : ℝ → ℝ} (hc : Continuous φ)
    (hp : Function.Periodic φ (2 * Real.pi)) :
    ∃ s t, 0 ≤ s ∧ s < t ∧ t < 2 * Real.pi ∧ φ s = φ t := by
  have hpi := Real.pi_pos
  have hψ : Continuous fun t => φ (t + Real.pi) - φ t :=
    (hc.comp (continuous_id.add continuous_const)).sub hc
  have h2 : φ (Real.pi + Real.pi) = φ 0 := by
    have := hp 0
    rw [zero_add] at this
    rw [← this]
    congr 1
    ring
  have hmem : (0 : ℝ) ∈ Set.uIcc (φ (0 + Real.pi) - φ 0) (φ (Real.pi + Real.pi) - φ Real.pi) := by
    rw [h2, zero_add, Set.mem_uIcc]
    rcases le_total (φ Real.pi) (φ 0) with h | h
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  obtain ⟨t₀, ht₀, h0⟩ := intermediate_value_uIcc (a := 0) (b := Real.pi) hψ.continuousOn hmem
  rw [Set.uIcc_of_le hpi.le] at ht₀
  have h0' : φ (t₀ + Real.pi) = φ t₀ := by
    have : φ (t₀ + Real.pi) - φ t₀ = 0 := h0
    linarith
  rcases eq_or_lt_of_le ht₀.2 with h | h
  · refine ⟨0, Real.pi, le_rfl, hpi, by linarith, ?_⟩
    rw [h, h2] at h0'
    exact h0'
  · exact ⟨t₀, t₀ + Real.pi, ht₀.1, by linarith, by linarith, h0'.symm⟩

/-- A knot of the thickened torus which is the image, at a constant level, of a closed curve
`t ↦ (x t, y t)` of the plane under the covering `(x, y) ↦ (e^{ix}, e^{iy})` is not carried into
the meridian by a continuous injective map of the thickened torus to itself: the first
coordinate of the image has a continuous angle function of period `2π`, which takes some value
twice on a period, while the meridian is traversed only once. -/
theorem not_image_carrier_subset_torusMeridianLink
    {K : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 1}
    {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y)
    (hxp : Function.Periodic x (2 * Real.pi)) (hyp : Function.Periodic y (2 * Real.pi))
    {z : unitInterval} (hK : ∀ t, K 0 t = ((Circle.exp (x t), Circle.exp (y t)), z))
    {Φ : (Circle × Circle) × unitInterval → (Circle × Circle) × unitInterval}
    (hΦ : Continuous Φ) (hinj : Function.Injective Φ) :
    ¬ Φ '' K.carrier ⊆ torusMeridianLink.carrier := by
  intro hsub
  have hcov := Circle.isCoveringMap_exp
  have hG : Continuous fun p : ℝ × ℝ => (Φ ((Circle.exp p.1, Circle.exp p.2), z)).1.1 :=
    continuous_fst.comp (continuous_fst.comp (hΦ.comp
      (((Circle.exp.continuous.comp continuous_fst).prodMk
        (Circle.exp.continuous.comp continuous_snd)).prodMk continuous_const)))
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (Φ ((Circle.exp 0, Circle.exp 0), z)).1.1
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    (⟨fun p : ℝ × ℝ => (Φ ((Circle.exp p.1, Circle.exp p.2), z)).1.1, hG⟩ : C(ℝ × ℝ, Circle))
    (0, 0) e₀ he₀
  have hθ' : ∀ p : ℝ × ℝ,
      Circle.exp (θ p) = (Φ ((Circle.exp p.1, Circle.exp p.2), z)).1.1 :=
    fun p => congrFun hθ p
  have hc : Continuous fun t : ℝ => θ (x t, y t) := θ.continuous.comp (hx.prodMk hy)
  have hper : Function.Periodic (fun t : ℝ => θ (x t, y t)) (2 * Real.pi) := fun t => by
    show θ (x (t + 2 * Real.pi), y (t + 2 * Real.pi)) = θ (x t, y t)
    rw [hxp t, hyp t]
  obtain ⟨s, t, hs, hst, ht, heq⟩ := exists_lt_eq_of_periodic hc hper
  have key : ∀ u : ℝ, Φ (K 0 u) = ((Circle.exp (θ (x u, y u)), 1), half) := by
    intro u
    have hm : Φ (K 0 u) ∈ torusMeridianLink.carrier :=
      hsub ⟨_, Knot.Link.mem_carrier.2 ⟨0, u, rfl⟩, rfl⟩
    obtain ⟨i, v, hv⟩ := Knot.Link.mem_carrier.1 hm
    rw [← hv]
    have h1 : Circle.exp v = Circle.exp (θ (x u, y u)) := by
      rw [hθ', ← hK u]
      exact congrArg (fun q : (Circle × Circle) × unitInterval => q.1.1) hv
    show ((Circle.exp v, 1), half) = _
    rw [h1]
  have h2 : K 0 s = K 0 t := hinj (by rw [key s, key t, heq])
  obtain ⟨-, k, hk⟩ := K.injective' 0 0 s t h2
  have hpi := Real.pi_pos
  have h3 : (-1 : ℝ) < k := by nlinarith
  have h4 : (k : ℝ) < 0 := by nlinarith
  have h5 : (-1 : ℤ) < k := by exact_mod_cast h3
  have h6 : k < 0 := by exact_mod_cast h4
  omega

/-- The equator of the sphere at the constant level `z`. -/
def unknotS2At (z : unitInterval) : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 1 :=
  shadowLink (fun _ => equator) (fun _ _ => z)
    (fun _ => contMDiff_latitude _ _ _) (fun _ => contMDiff_const)
    (fun _ => periodic_latitude _ _ _) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_latitude_ne_zero _ _ _ one_ne_zero t))
    (fun i j _ _ h _ => ⟨Subsingleton.elim i j, latitude_inj _ _ _ one_ne_zero h⟩)

/-- A smooth path of levels from one half, at time `0`, to one third, at time `1`. -/
def levelPath (u : ℝ) : unitInterval :=
  ⟨5 / 12 + Real.cos (Real.pi * u) / 12, by
    constructor <;> linarith [Real.neg_one_le_cos (Real.pi * u), Real.cos_le_one (Real.pi * u)]⟩

theorem levelPath_zero : levelPath 0 = half := by
  apply Subtype.ext
  simp only [levelPath, half, mul_zero, Real.cos_zero]
  norm_num

theorem levelPath_one : levelPath 1 = third := by
  apply Subtype.ext
  simp only [levelPath, third, mul_one, Real.cos_pi]
  norm_num

theorem contMDiff_levelPath : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ levelPath :=
  contMDiff_unitInterval_mk (f := fun u => 5 / 12 + Real.cos (Real.pi * u) / 12)
    (contDiff_const.add ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 12)) _

/-- Lowering the equator from level one half to level one third is an isotopy in the thickened
sphere. -/
theorem isotopic_unknotS2_unknotS2At_third : unknotS2.IsotopicB (unknotS2At third) := by
  have hF : Knot.Link.IsSmoothFamily fun u : ℝ => unknotS2At (levelPath u) := fun i =>
    ((contMDiff_latitude 1 0 (by norm_num)).comp contMDiff_snd).prodMk
      (contMDiff_levelPath.comp contMDiff_fst)
  have h := Knot.Link.isotopic_of_isSmoothFamily hF 0 1
  rw [levelPath_zero, levelPath_one] at h
  exact h

theorem unknotS2At_mem_interior {z : unitInterval} (hz : 0 < (z : ℝ) ∧ (z : ℝ) < 1) (i : Fin 1)
    (t : ℝ) : 0 < ((unknotS2At z i t).2 : ℝ) ∧ ((unknotS2At z i t).2 : ℝ) < 1 :=
  hz

section Spread

/-! ### Two stacked equators are moved apart -/

/-- The radius `1 / √(1 + u²)` of the circles of latitude of the spread family. -/
def spreadRadius (u : ℝ) : ℝ := (Real.sqrt (1 + u ^ 2))⁻¹

/-- The heights `± u / √(1 + u²)` of the circles of latitude of the spread family. -/
def spreadHeight (i : Fin 2) (u : ℝ) : ℝ :=
  (if i = 0 then 1 else -1) * u * (Real.sqrt (1 + u ^ 2))⁻¹

theorem sqrt_one_add_sq_pos (u : ℝ) : 0 < Real.sqrt (1 + u ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

theorem spreadRadius_pos (u : ℝ) : 0 < spreadRadius u := inv_pos.2 (sqrt_one_add_sq_pos u)

theorem spread_sq (i : Fin 2) (u : ℝ) : spreadRadius u ^ 2 + spreadHeight i u ^ 2 = 1 := by
  have h1 : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have h2 := (sqrt_one_add_sq_pos u).ne'
  have h3 : ((if i = 0 then (1 : ℝ) else -1)) ^ 2 = 1 := by split_ifs <;> norm_num
  simp only [spreadRadius, spreadHeight, mul_pow, inv_pow, h1, h3]
  field_simp

theorem spreadHeight_injective {u : ℝ} (hu : u ≠ 0) :
    Function.Injective fun i : Fin 2 => spreadHeight i u := by
  have h2 := (sqrt_one_add_sq_pos u).ne'
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [spreadHeight] at h; grind)

/-- The level of the `i`-th component of the stacked equators. -/
def stackedLevel (i : Fin 2) : unitInterval := if i = 0 then third else twoThirds

theorem stackedLevel_injective : Function.Injective stackedLevel := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [stackedLevel, third_ne_twoThirds, third_ne_twoThirds.symm]

/-- The circles of latitude at the heights `± u / √(1 + u²)` of the unit sphere, at the levels one
third and two thirds of the thickened sphere. -/
def spreadS2 (u : ℝ) : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 2 :=
  shadowLink (fun i => latitude (spreadRadius u) (spreadHeight i u) (spread_sq i u))
    (fun i _ => stackedLevel i)
    (fun _ => contMDiff_latitude _ _ _) (fun _ => contMDiff_const)
    (fun _ => periodic_latitude _ _ _) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_latitude_ne_zero _ _ _ (spreadRadius_pos u).ne' t))
    (fun i j _ _ h hh => by
      have hij : i = j := stackedLevel_injective hh
      subst hij
      exact ⟨rfl, latitude_inj _ _ _ (spreadRadius_pos u).ne' h⟩)

theorem spreadS2_zero : spreadS2 0 = stackedS2 := by
  apply Knot.Link.ext
  intro i t
  refine Prod.ext (Subtype.ext ?_) rfl
  show latitudeAux (spreadRadius 0) (spreadHeight i 0) t = latitudeAux 1 0 t
  simp [spreadRadius, spreadHeight]

theorem spreadS2_mem_interior (u : ℝ) (i : Fin 2) (t : ℝ) :
    0 < ((spreadS2 u i t).2 : ℝ) ∧ ((spreadS2 u i t).2 : ℝ) < 1 := by
  fin_cases i
  exacts [third_mem_Ioo, twoThirds_mem_Ioo]

theorem contDiff_spreadRadius : ContDiff ℝ ∞ spreadRadius := by
  have h : ContDiff ℝ ∞ fun u : ℝ => Real.sqrt (1 + u ^ 2) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun u => by positivity
  exact h.inv fun u => (sqrt_one_add_sq_pos u).ne'

theorem contDiff_spreadHeight (i : Fin 2) : ContDiff ℝ ∞ (spreadHeight i) :=
  (contDiff_const.mul contDiff_id).mul contDiff_spreadRadius

/-- The spread family is a smooth family of links. -/
theorem isSmoothFamily_spreadS2 : Knot.Link.IsSmoothFamily spreadS2 := by
  intro i
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      latitudeAux (spreadRadius p.1) (spreadHeight i p.1) p.2 := by
    rw [contDiff_euclidean]
    intro k
    have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => spreadRadius p.1 :=
      contDiff_spreadRadius.comp contDiff_fst
    fin_cases k
    · simpa [latitudeAux] using hr.mul (Real.contDiff_cos.comp contDiff_snd)
    · simpa [latitudeAux] using hr.mul (Real.contDiff_sin.comp contDiff_snd)
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ => spreadHeight i p.1
      exact (contDiff_spreadHeight i).comp contDiff_fst
  exact (Manifold.contMDiff_sphere_prod_of_contDiff hg
    (fun p => latitudeAux_mem (spread_sq i p.1) p.2)).prodMk contMDiff_const

/-- The two stacked equators are isotopic, in the thickened sphere, to two circles of latitude at
different heights. -/
theorem isotopic_stackedS2_spreadS2 : stackedS2.IsotopicB (spreadS2 1) := by
  have h := Knot.Link.isotopic_of_isSmoothFamily isSmoothFamily_spreadS2 0 1
  rwa [spreadS2_zero] at h

/-- Two points of the spread link at the parameter `u ≠ 0` which lie over the same point of the
sphere are on the same component. -/
theorem spreadS2_index_eq {u : ℝ} (hu : u ≠ 0) {i j : Fin 2} {s t : ℝ}
    (h : (spreadS2 u i s).1 = (spreadS2 u j t).1) : i = j := by
  have h1 : (latitude (spreadRadius u) (spreadHeight i u) (spread_sq i u) s :
      EuclideanSpace ℝ (Fin 3)) 2 = (latitude (spreadRadius u) (spreadHeight j u)
        (spread_sq j u) t : EuclideanSpace ℝ (Fin 3)) 2 :=
    congrArg (fun x : S2 => (x : EuclideanSpace ℝ (Fin 3)) 2) h
  rw [latitude_coord_two, latitude_coord_two] at h1
  exact spreadHeight_injective hu h1

theorem mfderiv_spreadS2_fst_ne_zero (u : ℝ) (i : Fin 2) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => (spreadS2 u i t).1) t ≠ 0 :=
  mfderiv_latitude_ne_zero (spreadRadius u) (spreadHeight i u) (spread_sq i u)
    (spreadRadius_pos u).ne' t

end Spread

/-! ### Pushing a link of a thickened manifold away from the boundary -/

section Squeeze

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The differential of the inclusion of the unit interval in the line is injective, also at the
two end points. -/
theorem mfderiv_val_injective (z : unitInterval) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) z) := by
  have h1 := mfderiv_subtypeVal_Icc_one (x := 0) (y := 1) z
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hw : (1 : TangentSpace (𝓡∂ 1) z) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one (α := ℝ) h1
  have hfin : Module.finrank ℝ (TangentSpace (𝓡∂ 1) z) = 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : TangentSpace (𝓡∂ 1) z) hw).1 hfin v
  rw [map_smul, h1] at hv
  have hc : c = 0 := by
    have : c • (1 : ℝ) = 0 := hv
    simpa using this
  rw [hc, zero_smul]

/-- A curve in the unit interval whose composite with the inclusion in the line has zero
differential has zero differential. -/
theorem mfderiv_eq_zero_of_val {g : ℝ → unitInterval} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) g t)
    (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => (g s : ℝ)) t = 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) g t = 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) (g t) :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiable hn _
  have hcomp := mfderiv_comp t hval hg
  have h' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((Subtype.val : unitInterval → ℝ) ∘ g) t = 0 := h
  rw [h'] at hcomp
  refine ContinuousLinearMap.ext fun v => ?_
  apply mfderiv_val_injective (g t)
  have h3 := congrArg (fun L : ℝ →L[ℝ] ℝ => L v) hcomp
  show mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) (g t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) g t v) =
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) (g t) 0
  rw [map_zero]
  exact h3.symm

/-- At every parameter, the shadow or the height of a component of a link in a thickened
manifold has nonzero differential. -/
theorem mfderiv_fst_ne_zero_or_height (L : Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n)
    (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => (L i s).1) t ≠ 0 ∨
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => ((L i s).2 : ℝ)) t ≠ 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => (L i s).1) t :=
    ((contMDiff_fst.comp (L.contMDiff i)).mdifferentiable hn) t
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun s => (L i s).2) t :=
    ((contMDiff_snd.comp (L.contMDiff i)).mdifferentiable hn) t
  have h3 := mfderiv_eq_zero_of_val h2 hcon.2
  apply L.mfderiv_ne_zero i t
  have h4 : L i = fun s => ((L i s).1, (L i s).2) := rfl
  rw [h4, mfderiv_prodMk h1 h2, hcon.1, h3]
  rfl

/-- The affine map `z ↦ a + (1 - 2a) z` maps the unit interval into itself when
`0 ≤ a ≤ 1/4`. -/
theorem squeeze_mem {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 4)) (z : unitInterval) :
    a + (1 - 2 * a) * (z : ℝ) ∈ unitInterval := by
  obtain ⟨h0, h1⟩ := ha
  obtain ⟨hz0, hz1⟩ := z.2
  constructor <;> nlinarith

/-- The squeezed height of a component of a link is a smooth map to the unit interval. -/
theorem contMDiff_squeezeHeight {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 4))
    (L : Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞
      fun t => (⟨a + (1 - 2 * a) * ((L i t).2 : ℝ), squeeze_mem ha _⟩ : unitInterval) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t => ((L i t).2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp (L.contMDiff i))
  have hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t => a + (1 - 2 * a) * ((L i t).2 : ℝ) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).comp_contMDiff hs
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  exact ⟨hr.continuous.subtype_mk _, hr⟩

/-- The link `L` of a thickened manifold pushed towards the middle level by the map
`(x, z) ↦ (x, a + (1 - 2a) z)`, for `0 ≤ a ≤ 1/4`. -/
def squeezeLink [IsManifold I ∞ M] [T2Space M] (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 4))
    (L : Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n) :
    Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n :=
  shadowLink (fun i t => (L i t).1)
    (fun i t => ⟨a + (1 - 2 * a) * ((L i t).2 : ℝ), squeeze_mem ha _⟩)
    (fun i => contMDiff_fst.comp (L.contMDiff i)) (contMDiff_squeezeHeight ha L)
    (fun i t => by simp only [L.periodic i t])
    (fun i t => by simp only [L.periodic i t])
    (fun i t => by
      have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
      have hb : (1 - 2 * a) ≠ 0 := by
        have := ha.2
        intro h0
        linarith
      rcases mfderiv_fst_ne_zero_or_height L i t with h | h
      · exact Or.inl h
      · right
        have hg : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞
            fun z : unitInterval => ((z : ℝ) - a) / (1 - 2 * a) :=
          ((contDiff_id.sub contDiff_const).div_const _).comp_contMDiff contMDiff_subtypeVal_Icc
        refine mfderiv_ne_zero_of_comp
          (g := fun z : unitInterval => ((z : ℝ) - a) / (1 - 2 * a)) (I' := 𝓘(ℝ, ℝ))
          ((hg.mdifferentiable hn) _) (((contMDiff_squeezeHeight ha L i).mdifferentiable hn) t) ?_
        have h1 : ((fun z : unitInterval => ((z : ℝ) - a) / (1 - 2 * a)) ∘ fun t =>
            (⟨a + (1 - 2 * a) * ((L i t).2 : ℝ), squeeze_mem ha _⟩ : unitInterval)) =
            fun s => ((L i s).2 : ℝ) := by
          funext s
          show (a + (1 - 2 * a) * ((L i s).2 : ℝ) - a) / (1 - 2 * a) = ((L i s).2 : ℝ)
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hb]
        rw [h1]
        exact h)
    (fun i j s t h1 h2 => by
      refine L.injective (Prod.ext h1 (Subtype.ext ?_))
      have h3 : a + (1 - 2 * a) * ((L i s).2 : ℝ) = a + (1 - 2 * a) * ((L j t).2 : ℝ) :=
        congrArg Subtype.val h2
      have hb : (1 - 2 * a) ≠ 0 := by
        have := ha.2
        intro h0
        linarith
      exact mul_left_cancel₀ hb (add_left_cancel h3))

theorem squeezeLink_apply [IsManifold I ∞ M] [T2Space M] (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 4))
    (L : Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n) (i : Fin n) (t : ℝ) :
    squeezeLink a ha L i t =
      ((L i t).1, ⟨a + (1 - 2 * a) * ((L i t).2 : ℝ), squeeze_mem ha _⟩) := rfl

/-- Squeezing by nothing does nothing. -/
theorem squeezeLink_of_eq_zero [IsManifold I ∞ M] [T2Space M]
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 4)) (h0 : a = 0)
    (L : Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n) : squeezeLink a ha L = L := by
  subst h0
  refine Knot.Link.ext fun i t => ?_
  show squeezeLink 0 ha L i t = L i t
  rw [squeezeLink_apply]
  exact Prod.ext rfl (Subtype.ext (by simp))

/-- A link squeezed by a positive amount lies in the interior of the thickened manifold. -/
theorem squeezeLink_mem_interior [IsManifold I ∞ M] [T2Space M]
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 4)) (h0 : 0 < a)
    (L : Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n) (i : Fin n) (t : ℝ) :
    0 < ((squeezeLink a ha L i t).2 : ℝ) ∧ ((squeezeLink a ha L i t).2 : ℝ) < 1 := by
  obtain ⟨hz0, hz1⟩ := (L i t).2.2
  have h1 := ha.2
  rw [squeezeLink_apply]
  constructor
  · show 0 < a + (1 - 2 * a) * ((L i t).2 : ℝ)
    nlinarith
  · show a + (1 - 2 * a) * ((L i t).2 : ℝ) < 1
    nlinarith

/-- Squeezing the members of a smooth family of links by amounts which depend smoothly on the
parameter gives a smooth family of links. -/
theorem isSmoothFamily_squeezeLink [IsManifold I ∞ M] [T2Space M]
    {F : ℝ → Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n}
    (hF : Knot.Link.IsSmoothFamily F) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha' : ∀ u, a u ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    Knot.Link.IsSmoothFamily fun u => squeezeLink (a u) (ha' u) (F u) := fun i => by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × ℝ => ((F p.1 i p.2).2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp (hF i))
  have hr : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × ℝ => a p.1 + (1 - 2 * a p.1) * ((F p.1 i p.2).2 : ℝ) := by
    have ha1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => a p.1 :=
      ha.contMDiff.comp contMDiff_fst
    have hpair : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        fun p : ℝ × ℝ => (a p.1, ((F p.1 i p.2).2 : ℝ)) := ha1.prodMk_space hs
    have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 + (1 - 2 * q.1) * q.2 :=
      contDiff_fst.add ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul contDiff_snd)
    exact hf.comp_contMDiff hpair
  refine (contMDiff_fst.comp (hF i)).prodMk ?_
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  exact ⟨hr.continuous.subtype_mk _, hr⟩

/-- An isotopy between two links in the interior of a thickened manifold can be replaced by an
isotopy through links in the interior: the members of the family are squeezed towards the middle
level, by an amount which vanishes at the two ends. -/
theorem exists_interior_family [IsManifold I ∞ M] [T2Space M]
    {L L' : Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n}
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (hL' : ∀ i t, 0 < ((L' i t).2 : ℝ) ∧ ((L' i t).2 : ℝ) < 1) (h : L.IsotopicB L') :
    ∃ F : ℝ → Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod (𝓡∂ 1)) ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧
        F 0 = L ∧ F 1 = L' ∧ ∀ u i t, 0 < ((F u i t).2 : ℝ) ∧ ((F u i t).2 : ℝ) < 1 := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hδ : ∀ u : ℝ, Real.sin (Real.pi * u) ^ 2 / 4 ∈ Set.Icc (0 : ℝ) (1 / 4) := fun u =>
    ⟨by positivity, by linarith [Real.sin_sq_le_one (Real.pi * u)]⟩
  have hδs : ContDiff ℝ ∞ fun u : ℝ => Real.sin (Real.pi * u) ^ 2 / 4 :=
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2).div_const 4
  have hφ : ContDiff ℝ ∞ fun u : ℝ => Real.sin (Real.pi * u / 2) ^ 2 :=
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const 2)).pow 2
  refine ⟨fun u => squeezeLink (Real.sin (Real.pi * u) ^ 2 / 4) (hδ u)
      (F (Real.sin (Real.pi * u / 2) ^ 2)),
    isSmoothFamily_squeezeLink (Knot.Link.IsSmoothFamily.comp hF hφ) hδs hδ, ?_, ?_, ?_⟩
  · show squeezeLink (Real.sin (Real.pi * 0) ^ 2 / 4) (hδ 0)
      (F (Real.sin (Real.pi * 0 / 2) ^ 2)) = F 0
    rw [squeezeLink_of_eq_zero _ (by simp)]
    simp
  · show squeezeLink (Real.sin (Real.pi * 1) ^ 2 / 4) (hδ 1)
      (F (Real.sin (Real.pi * 1 / 2) ^ 2)) = F 1
    rw [squeezeLink_of_eq_zero _ (by simp)]
    have h1 : Real.sin (Real.pi * 1 / 2) ^ 2 = 1 := by
      rw [mul_one, Real.sin_pi_div_two]
      norm_num
    rw [h1]
  · intro u i t
    show 0 < ((squeezeLink (Real.sin (Real.pi * u) ^ 2 / 4) (hδ u)
        (F (Real.sin (Real.pi * u / 2) ^ 2)) i t).2 : ℝ) ∧
      ((squeezeLink (Real.sin (Real.pi * u) ^ 2 / 4) (hδ u)
        (F (Real.sin (Real.pi * u / 2) ^ 2)) i t).2 : ℝ) < 1
    by_cases h0 : Real.sin (Real.pi * u) ^ 2 / 4 = 0
    · rw [squeezeLink_of_eq_zero _ h0]
      have h1 : Real.sin (Real.pi * u) = 0 := by
        have : Real.sin (Real.pi * u) ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have h2 : Real.sin (Real.pi * u) =
          2 * Real.sin (Real.pi * u / 2) * Real.cos (Real.pi * u / 2) := by
        rw [← Real.sin_two_mul]
        congr 1
        ring
      rw [h1] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · have h4 : Real.sin (Real.pi * u / 2) = 0 := by linarith
        rw [h4]
        norm_num
        exact hL i t
      · have h4 : Real.sin (Real.pi * u / 2) ^ 2 = 1 := by
          have := Real.sin_sq_add_cos_sq (Real.pi * u / 2)
          rw [h3] at this
          linarith
        rw [h4]
        exact hL' i t
    · exact squeezeLink_mem_interior _ (lt_of_le_of_ne (hδ u).1 (Ne.symm h0)) _ i t

end Squeeze

end Virtual.Witnesses
