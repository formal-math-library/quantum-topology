import Canon.Lemmas.Supergeometry.Line.CircleSpinors
import Canon.Lemmas.Supergeometry.Line.CoreGerm
import Canon.Lemmas.Supergeometry.Line.Direction
import Canon.Lemmas.Supergeometry.Line.GreenForm

/-!
# The spinors on a core

Over a point the spinors on the core of an object are given by a real number for each point of the
core, and the boundary term of Green's formula is a sum of squares with signs.

## Main definitions

* `Supermanifold.LineObject.restrictCore`: the restriction of harmonic spinors to the core.

## Main results

* `Supermanifold.LineObject.exists_coordinates`: the coordinates.
* `Supermanifold.LineObject.IsGreenForm.exists_polar_ne_zero`: the form is nondegenerate.
* `Supermanifold.LineObject.restrictCore_ne_zero`: nonzero harmonic spinors on a connected object
  do not vanish on its core.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold.LineObject

variable {S : Supermanifold.{u}} (Y : LineObject S)

theorem direction_eq_one_or (y : range Y.incl) :
    ((Y.direction y : ℤ) : ℝ) = 1 ∨ ((Y.direction y : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or (Y.direction y) with h | h <;> simp [h]

/-- Over a point a spinor on the core is given by its coefficients in charts around the points of
the core, and the boundary term of Green's formula is the sum of their squares with the signs of the
time on the positive side. -/
theorem exists_coordinates (hS : S.IsPoint) {c : Y.core.space → LineChart Y.total}
    (hc : ∀ y, c y ∈ Y.atlas) (hy : ∀ y, Y.incl y ∈ (c y).domain) :
    ∃ e : Y.Spinor ≃ₗ[ℝ] (Y.core.space → ℝ),
      (∀ a y, IsMultipleAt a.1 (Y.incl.pullback (c y).domain (c y).coords.odd) y (e a y)) ∧
        ∀ Q : QuadraticForm ℝ Y.Spinor, Y.IsGreenForm Q → ∀ a,
          Q a = ∑ᶠ y, (Y.direction ⟨Y.incl y, y, rfl⟩ : ℤ) * e a y ^ 2 := by
  have he : Y.core.evenDim = 0 := Y.evenDim_core.trans hS.1
  choose r hr hr' using fun y => Y.existsUnique_isMultipleAt hS (hc y) (hy y)
  let L : Y.Spinor →ₗ[ℝ] (Y.core.space → ℝ) :=
    { toFun := fun a y => r y a
      map_add' := fun a b => funext fun y => (hr' y _ _ ((hr y a).add (hr y b))).symm
      map_smul' := fun s a => funext fun y => (hr' y _ _ ((hr y a).smul s)).symm }
  have hL : Function.Bijective L := by
    refine ⟨(injective_iff_map_eq_zero L).2 fun a ha =>
      Subtype.ext (eq_of_locally_eq fun y _ => ?_), fun s => ?_⟩
    · obtain ⟨W, hW, hW', hyW, e⟩ := hr y a
      exact ⟨W, hW, hyW, e.trans (by
        rw [show r y a = 0 from congrFun ha y, zero_smul]; exact (map_zero _).symm)⟩
    · let W (y : Y.core.space) : Opens Y.core.space :=
        Y.core.chartDomain y ⊓ Opens.comap Y.incl.toContinuousMap (c y).domain
      have hW {y z} (h : z ∈ W y) : z = y := (Y.core.chartDomain_eq_singleton he y).subset h.1
      let θ (y) : Y.core.functions (W y) :=
        Y.core.restrict inf_le_right (Y.incl.pullback (c y).domain (c y).coords.odd)
      obtain ⟨a, ha, hu⟩ := existsUnique_glue (M := Y.core) (U := ⊤) (W := W) (fun _ => le_top)
        (fun y _ => ⟨y, Y.core.mem_chartDomain y, hy y⟩) (fun y => s y • θ y) fun y z => by
          by_cases h : y = z
          · subst h
            rfl
          · exact (Y.core.subsingleton_functions (U := W y ⊓ W z) fun x hx =>
              h ((hW hx.1).symm.trans (hW hx.2))).elim _ _
      refine ⟨⟨a, ?_⟩, funext fun y => (hr' y _ _ ⟨W y, le_top, inf_le_right,
        ⟨Y.core.mem_chartDomain y, hy y⟩, ha y⟩).symm⟩
      refine eq_of_locally_eq fun y _ => ⟨W y, le_top, ⟨Y.core.mem_chartDomain y, hy y⟩, ?_⟩
      have hθ : (Y.core.functions _).parity (θ y) = -θ y :=
        ((Y.core.restrict _).map_parity _).symm.trans
          ((congrArg _ (Y.parity_pullback_odd (c y))).trans (map_neg _ _))
      rw [(Y.core.restrict _).map_parity, map_neg, ha y, map_smul, hθ, smul_neg]
  refine ⟨.ofBijective L hL, fun a y => hr y a, fun Q ⟨_, _, hQ⟩ a => ?_⟩
  obtain ⟨ε, s, e, h⟩ := hQ a
  refine e.trans ((Finset.sum_congr rfl fun y _ => ?_).trans (finsum_eq_sum_of_fintype _).symm)
  obtain ⟨hε, c', hc', hy', hp, hs⟩ := h y
  refine Y.mul_sq_eq_mul_sq hS hc' (hc y) hy' (hy y) hε (Y.direction_eq_one_or _) hp ?_ hs (hr y a)
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (Y.eventually_mem_side_iff (hc y) ⟨Y.incl y, y, rfl⟩ (hy y))] with z hz hz'
  exact (hz.1.1 hz').trans_eq (congrArg _ (dif_pos z.2))

/-- The boundary term of Green's formula is nondegenerate. -/
theorem IsGreenForm.exists_polar_ne_zero {Y : LineObject S} {Q : QuadraticForm ℝ Y.Spinor}
    (hQ : Y.IsGreenForm Q) {a : Y.Spinor} (ha : a ≠ 0) : ∃ b, QuadraticMap.polar Q b a ≠ 0 := by
  classical
  choose c hc hy using fun y => Y.exists_chart (Y.incl y)
  obtain ⟨e, -, h⟩ := Y.exists_coordinates hQ.1 hc hy
  obtain ⟨y, hay⟩ := Function.ne_iff.1 ((map_ne_zero_iff e e.injective).2 ha)
  have := Y.finite_core hQ.1
  have := Fintype.ofFinite Y.core.space
  refine ⟨e.symm (Pi.single y 1), ?_⟩
  have key : QuadraticMap.polar Q (e.symm (Pi.single y 1)) a =
      2 * (Y.direction ⟨Y.incl y, y, rfl⟩ : ℤ) * e a y := by
    simp only [QuadraticMap.polar, h Q hQ, finsum_eq_sum_of_fintype, map_add, e.apply_symm_apply,
      Pi.add_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single y (fun z _ hz => by simp [hz]) (by simp), Pi.single_eq_same]
    ring
  rw [key]
  rcases Y.direction_eq_one_or ⟨Y.incl y, y, rfl⟩ with h | h <;> simpa [h] using hay

/-- The restriction of harmonic spinors to the core of an object. -/
def restrictCore : harmonicSpinors Y.toLineFamily ⊤ →ₗ[ℝ] Y.Spinor :=
  (Y.incl.pullback ⊤).toAlgHom.toLinearMap.restrict fun a ha =>
    ((Y.incl.pullback ⊤).map_parity a).symm.trans
      ((congrArg _ (ha.1)).trans (map_neg _ _))

theorem isPullback_restrictCore (a : harmonicSpinors Y.toLineFamily ⊤) :
    Y.inclGerm.IsPullback a.1 (Y.restrictCore a).1 :=
  (show Y.incl.pullTo le_top a.1 = (Y.restrictCore a).1 from Y.core.restrict_refl _ _) ▸
    Y.isPullback_inclGerm le_top a.1

/-- On a connected object nonzero harmonic spinors do not vanish on the core. -/
theorem restrictCore_ne_zero {S : Supermanifold.{0}} (hS : S.IsPoint)
    (Y : LineObject S) [PreconnectedSpace Y.total.space] [Nonempty Y.core.space]
    {a : harmonicSpinors Y.toLineFamily ⊤} (ha : a ≠ 0) : Y.restrictCore a ≠ 0 := fun h => ha <| by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨y⟩ := ‹Nonempty Y.core.space›
  obtain ⟨c, hc, hy⟩ := Y.exists_chart (Y.incl y)
  obtain ⟨r, hr⟩ := exists_isMultipleAt hS.2.1 a.2 hc hy trivial
  have hr' : IsMultipleAt (Y.restrictCore a).1 (Y.incl.pullback c.domain c.coords.odd) y r :=
    hr.pullback Y.incl
  obtain rfl : r = 0 := (Y.existsUnique_isMultipleAt hS hc hy (Y.restrictCore a)).unique hr' <| by
    rw [h]
    exact ⟨Opens.comap Y.incl.toContinuousMap c.domain, le_top, le_rfl, hy, by
      rw [zero_smul]; exact map_zero _⟩
  exact Subtype.ext (LineFamily.eq_zero_of_isMultipleAt hS.2.1 a.2 hc hy hr)

end Supermanifold.LineObject

end
