/-
Curves of period one and links with parameters modulo `2π` on a surface.
-/
import Canon.Lemmas.Knot.Reparam
import Canon.Other.Proofs.Skein.Curves

/-!
# Simple closed curves and links on a surface

`Canon.SimpleClosedCurve` has period one, the components of `Knot.Link` have period `2π`.  A change
of the unit of time turns each into the other, so a link is a family of pairwise disjoint simple
closed curves.

## Main definitions

* `Published3.Links.SurfaceCurve.ofLink`: the components of a link as simple closed curves.
* `Published3.Links.SurfaceCurve.toLink`: disjoint simple closed curves as a link.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Published3.Links.SurfaceCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

theorem contDiff_mul (c : ℝ) : ContDiff ℝ ∞ fun t : ℝ => c * t := contDiff_const.mul contDiff_id

theorem deriv_mul (c t : ℝ) : deriv (fun t : ℝ => c * t) t = c := by
  simp

/-- The integral part of the parameter does not matter. -/
theorem apply_fract (γ : Canon.SimpleClosedCurve I F) (t : ℝ) : γ (Int.fract t) = γ t := by
  have h := γ.periodic.sub_int_mul_eq (x := t) ⌊t⌋
  rwa [mul_one] at h

/-- The `i`-th component of a link, run through in the time one. -/
def ofLink (K : Knot.Link I F n) (i : Fin n) : Canon.SimpleClosedCurve I F where
  toFun t := K i (2 * π * t)
  contMDiff_toFun := (K.contMDiff i).comp (contDiff_mul _).contMDiff
  periodic t := by
    simp only [mul_add, mul_one]
    exact K.periodic i _
  injective_mod s t h := by
    obtain ⟨-, k, hk⟩ := K.injective h
    refine ⟨-k, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
    push_cast
    linarith
  immersion t h := by
    refine Knot.Link.mfderiv_comp_reparam_ne_zero (K.contMDiff i) (contDiff_mul (2 * π))
      (by rw [deriv_mul]; exact two_pi_pos.ne') (K.mfderiv_ne_zero i _) (t := t) ?_
    exact ContinuousLinearMap.ext_ring h

@[simp] theorem ofLink_apply (K : Knot.Link I F n) (i : Fin n) (t : ℝ) :
    ofLink K i t = K i (2 * π * t) := rfl

/-- The components of a link keep their points. -/
@[simp] theorem range_ofLink (K : Knot.Link I F n) (i : Fin n) :
    (ofLink K i).range = range (K i) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨2 * π * t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(2 * π)⁻¹ * t, congrArg (K i) (mul_inv_cancel_left₀ two_pi_pos.ne' t)⟩

/-- Different components of a link are disjoint. -/
theorem disjoint_range (K : Knot.Link I F n) :
    Pairwise fun i j => Disjoint (range (K i)) (range (K j)) := fun _ _ hij =>
  disjoint_left.2 fun _ ⟨_, hs⟩ ⟨_, ht⟩ => hij (K.injective (hs.trans ht.symm)).1

/-- Pairwise disjoint simple closed curves, as the components of a link. -/
def toLink [IsManifold I ∞ F] [T2Space F] (c : Fin n → Canon.SimpleClosedCurve I F)
    (hc : Pairwise fun i j => Disjoint (c i).range (c j).range) : Knot.Link I F n where
  toFun i t := c i ((2 * π)⁻¹ * t)
  contMDiff' i := (c i).contMDiff_toFun.comp (contDiff_mul _).contMDiff
  periodic' i t := by
    simp only [mul_add, inv_mul_cancel₀ two_pi_pos.ne']
    exact (c i).periodic _
  mfderiv_ne_zero' i t := Knot.Link.mfderiv_comp_reparam_ne_zero (c i).contMDiff_toFun
    (contDiff_mul _) (by rw [deriv_mul]; exact inv_ne_zero two_pi_pos.ne')
    fun h => (c i).immersion ((2 * π)⁻¹ * t) (congrArg (fun L => L (1 : ℝ)) h)
  injective' i j s t h := by
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hc hij) ⟨_, rfl⟩ ⟨_, h.symm⟩
    obtain ⟨k, hk⟩ := (c i).injective_mod _ _ h
    refine ⟨rfl, -k, mul_left_cancel₀ (inv_ne_zero two_pi_pos.ne') ?_⟩
    push_cast
    field_simp at hk ⊢
    linarith

@[simp] theorem toLink_apply [IsManifold I ∞ F] [T2Space F]
    (c : Fin n → Canon.SimpleClosedCurve I F)
    (hc : Pairwise fun i j => Disjoint (c i).range (c j).range) (i : Fin n) (t : ℝ) :
    toLink c hc i t = c i ((2 * π)⁻¹ * t) := rfl

/-- Changing the unit of time twice gives back the curves. -/
theorem ofLink_toLink [IsManifold I ∞ F] [T2Space F] (c : Fin n → Canon.SimpleClosedCurve I F)
    (hc : Pairwise fun i j => Disjoint (c i).range (c j).range) (i : Fin n) :
    (ofLink (toLink c hc) i).toFun = (c i).toFun :=
  funext fun t => congrArg (c i) (inv_mul_cancel_left₀ two_pi_pos.ne' t)

/-- The components of the link are the curves. -/
@[simp] theorem range_toLink [IsManifold I ∞ F] [T2Space F]
    (c : Fin n → Canon.SimpleClosedCurve I F)
    (hc : Pairwise fun i j => Disjoint (c i).range (c j).range) (i : Fin n) :
    range (toLink c hc i) = (c i).range := by
  rw [← range_ofLink]
  exact congrArg range (ofLink_toLink c hc i)

/-- Changing the unit of time twice gives back the link. -/
theorem toLink_ofLink [IsManifold I ∞ F] [T2Space F] (K : Knot.Link I F n) :
    toLink (ofLink K) (by simpa using disjoint_range K) = K :=
  Knot.Link.ext fun i t => congrArg (K i) (mul_inv_cancel_left₀ two_pi_pos.ne' t)

/-- A link with one component runs along one simple closed curve. -/
theorem range_ofLink_zero (K : Knot.Link I F 1) : (ofLink K 0).range = K.carrier := by
  rw [range_ofLink, Knot.Link.carrier]
  exact (iSup_unique fun i => range (K i)).symm

/-- One simple closed curve, as a link with one component. -/
def single [IsManifold I ∞ F] [T2Space F] (γ : Canon.SimpleClosedCurve I F) : Knot.Link I F 1 :=
  toLink (fun _ => γ) Subsingleton.pairwise

@[simp] theorem carrier_single [IsManifold I ∞ F] [T2Space F] (γ : Canon.SimpleClosedCurve I F) :
    (single γ).carrier = γ.range := by
  rw [← range_ofLink_zero]
  exact congrArg range (ofLink_toLink _ _ 0)

end Published3.Links.SurfaceCurve
