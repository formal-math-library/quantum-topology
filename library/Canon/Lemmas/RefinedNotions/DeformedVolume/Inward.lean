/-
Moving towards the axes of a cone metric.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisEnd
import Canon.Lemmas.Hyperbolic.Branched.Radial
import Canon.Lemmas.Hyperbolic.Branched.System

/-!
# Moving towards the axes

Inside the tubes about the axes of a branched developing map each point moves straight towards its
axis by a given distance.  This does not increase small distances, and each point of the tubes is
reached from one farther out.

## Main definitions

* `RefinedNotions.IsInward`.

## Main results

* `RefinedNotions.exists_ball_dist_inward_le`: **moving inward is locally contracting**.
* `RefinedNotions.exists_isInward_of_lt`: every point is reached.
-/

open Set Metric HypConvex Real

noncomputable section

namespace RefinedNotions

open Hyperbolic Hyperbolic.Branched Hyperbolic.ConeModel

/-- The point `z` lies `t` nearer to the set `K` than `x`, and at distance `t` from `x`. -/
def IsInward {X : Type*} [MetricSpace X] (K : Set X) (t : ℝ) (x z : X) : Prop :=
  dist x z = t ∧ infDist z K + t = infDist x K

section Convex

variable {X : Type*} [MetricSpace X] [CompleteSpace X]
  (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) {K : Set X}
  (hK : ∀ {c : ℝ → X} {p q}, IsSegment c p q → p ∈ K → q ∈ K → MapsTo c (Icc 0 1) K)
  (hne : K.Nonempty) (hcl : IsClosed K)
include hX hK hne hcl

/-- Moving towards a convex set by a given distance leads to one point. -/
theorem IsInward.unique {t : ℝ} {x z z' : X} (h : IsInward K t x z) (h' : IsInward K t x z') :
    z = z' := by
  obtain ⟨a, ha, hza⟩ := exists_foot hX hK hne hcl z
  obtain ⟨a', ha', hza'⟩ := exists_foot hX hK hne hcl z'
  have hxa : dist x a = infDist x K :=
    le_antisymm (by linarith [dist_triangle x z a, h.1, h.2]) (infDist_le_dist_of_mem ha)
  have hxa' : dist x a' = infDist x K :=
    le_antisymm (by linarith [dist_triangle x z' a', h'.1, h'.2]) (infDist_le_dist_of_mem ha')
  obtain rfl := foot_unique hX hK ha hxa ha' (by rw [hxa, hxa'])
  rcases (infDist_nonneg (x := x) (s := K)).eq_or_lt with h0 | h0
  · have ht : t = 0 := le_antisymm (by linarith [h.2, infDist_nonneg (x := z) (s := K)])
      (h.1 ▸ dist_nonneg)
    rw [← dist_eq_zero.1 (h.1.trans ht), ← dist_eq_zero.1 (h'.1.trans ht)]
  obtain ⟨c, hc⟩ := exists_segment_of_forall hX x a
  have ht : t / infDist x K ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (h.1 ▸ dist_nonneg) h0.le,
    (div_le_one h0).2 (by linarith [h.2, infDist_nonneg (x := z) (s := K)])⟩
  have key : ∀ {w}, IsInward K t x w → dist w a = infDist w K → c (t / infDist x K) = w :=
    fun {w} hw hwa => eq_of_dist_eq hX hc ht
      (by rw [hxa, div_mul_cancel₀ _ h0.ne', hw.1])
      (by rw [hxa, sub_mul, one_mul, div_mul_cancel₀ _ h0.ne', hwa, ← hw.2, add_sub_cancel_right])
  rw [← key h hza, ← key h' hza']

end Convex

/-- In cylindrical coordinates the points nearer to the axis are nearer to each other. -/
theorem dist_fermiPolar_sub_le {r r' t : ℝ} (ht : 0 ≤ t) (hr : t ≤ r) (hr' : t ≤ r')
    (θ ζ θ' ζ' : ℝ) :
    dist (fermiPolar (r - t) θ ζ) (fermiPolar (r' - t) θ' ζ') ≤
      dist (fermiPolar r θ ζ) (fermiPolar r' θ' ζ') := by
  rw [← abs_of_nonneg (dist_nonneg (x := fermiPolar (r - t) θ ζ)),
    ← abs_of_nonneg (dist_nonneg (x := fermiPolar r θ ζ)), ← cosh_le_cosh, cosh_dist_fermiPolar,
    cosh_dist_fermiPolar, cylCosh, cylCosh]
  have e1 : ∀ a b : ℝ, cosh a * cosh b = (cosh (a + b) + cosh (a - b)) / 2 := fun a b => by
    rw [cosh_add, cosh_sub]; ring
  have e2 : ∀ a b : ℝ, sinh a * sinh b = (cosh (a + b) - cosh (a - b)) / 2 := fun a b => by
    rw [cosh_add, cosh_sub]; ring
  have h1 : cosh (r - t + (r' - t)) ≤ cosh (r + r') := by
    rw [cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have h2 := mul_nonneg (sub_nonneg.2 ((cos_le_one (θ - θ')).trans (one_le_cosh (ζ - ζ'))))
    (sub_nonneg.2 h1)
  have a1 := e1 (r - t) (r' - t)
  have a2 := e2 (r - t) (r' - t)
  rw [sub_sub_sub_cancel_right] at a1 a2
  linear_combination h2 / 2 + cosh (ζ - ζ') * a1 - cos (θ - θ') * a2 -
    cosh (ζ - ζ') * e1 r r' + cos (θ - θ') * e2 r r'

/-- **Moving towards a line** of hyperbolic space does not increase distances. -/
theorem dist_inward_le_of_line {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {L : Set Hyperbolic.UpperHalfSpace} (hL : L = range fun t => g (fermiPolar 0 0 t))
    (hconv : ∀ {c : ℝ → Hyperbolic.UpperHalfSpace} {p q}, IsSegment c p q → p ∈ L → q ∈ L →
      MapsTo c (Icc 0 1) L) (hcl : IsClosed L)
    {t : ℝ} {u u' v v' : Hyperbolic.UpperHalfSpace} (h : IsInward L t u v)
    (h' : IsInward L t u' v') : dist v v' ≤ dist u u' := by
  have hne : L.Nonempty := hL ▸ range_nonempty _
  have hinf : ∀ {r}, 0 ≤ r → ∀ θ ζ, infDist (g (fermiPolar r θ ζ)) L = r := fun hr θ ζ => by
    rw [hL, range_comp' g fun t => fermiPolar 0 0 t, infDist_image g.isometry,
      infDist_fermiPolar hr]
  have key : ∀ {u v}, IsInward L t u v → ∃ r θ ζ, t ≤ r ∧ u = g (fermiPolar r θ ζ) ∧
      v = g (fermiPolar (r - t) θ ζ) := fun {u v} h => by
    obtain ⟨r, θ, ζ, hr, -, hu⟩ := exists_fermiPolar_eq (g⁻¹ u)
    have hu' : u = g (fermiPolar r θ ζ) := by rw [hu, IsometryEquiv.apply_inv_self]
    have h1 := h.2
    rw [hu', hinf hr] at h1
    have htr : t ≤ r := by linarith [infDist_nonneg (x := v) (s := L)]
    refine ⟨r, θ, ζ, htr, hu', IsInward.unique isHypBall_upperHalfSpace hconv hne hcl h ⟨?_, ?_⟩⟩
    · rw [hu', g.dist_eq, dist_fermiPolar, cylCosh, sub_self, sub_self, cosh_zero, cos_zero,
        one_mul, mul_one, ← cosh_sub, sub_sub_cancel, arcosh_cosh (h.1 ▸ dist_nonneg)]
    · rw [hinf (sub_nonneg.2 htr), hu', hinf hr, sub_add_cancel]
  obtain ⟨r, θ, ζ, hr, rfl, rfl⟩ := key h
  obtain ⟨r', θ', ζ', hr', rfl, rfl⟩ := key h'
  rw [g.dist_eq, g.dist_eq]
  exact dist_fermiPolar_sub_le (h.1 ▸ dist_nonneg) hr hr' θ ζ θ' ζ'

section Tubes

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {D : X → Hyperbolic.UpperHalfSpace}
  {S : Set X} {ι : Type*} {En : ι → EndData X} {t₁ R : ℝ} (hS : IsEndSystem D S En t₁)
  (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) (hR : ∀ i, R ≤ (En i).radius (1 / 20))
  (hsub : ∀ i, (En i).carrier ⊆ S) (hne : S.Nonempty)
include hS hX hR hsub hne

/-- A point of the tubes is nearest to one axis. -/
theorem exists_infDist_carrier_eq {x : X} (hx : infDist x S < R) :
    ∃ i, infDist x (En i).carrier = infDist x S ∧ ∀ j, infDist x (En j).carrier < R → j = i := by
  obtain ⟨s, hs, hxs⟩ := (infDist_lt_iff hne).1 hx
  obtain ⟨i, hi⟩ := hS.sing_subset s hs
  have hxi : infDist x (En i).carrier < R := (infDist_le_dist_of_mem hi).trans_lt hxs
  have hj : ∀ j, infDist x (En j).carrier < R → j = i := fun j hj => by
    by_contra hne
    linarith [hS.radius_add_le_infDist hX hne x, hR i, hR j]
  refine ⟨i, le_antisymm ((le_infDist hne).2 fun y hy => ?_)
    (infDist_le_infDist_of_subset (hsub i) (hS.isEnd i).nonempty), hj⟩
  obtain ⟨j, hyj⟩ := hS.sing_subset y hy
  by_cases h : infDist x (En j).carrier < R
  · rw [hj j h] at hyj
    exact infDist_le_dist_of_mem hyj
  · linarith [infDist_le_dist_of_mem (x := x) hyj]

omit hsub hne in
/-- In a tube the developing map keeps the distance from the axis. -/
theorem infDist_dev_eq {x : X} {i : ι} (hx : infDist x (En i).carrier < R) :
    infDist (D x) (D '' (En i).carrier) = infDist x (En i).carrier :=
  (hS.isEnd i).infDist_map hX hS.developing (hS.free hX (by linarith [hR i]))

variable (hline : ∀ i, ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
  D '' (En i).carrier = range fun t => g (fermiPolar 0 0 t))
include hline

/-- **Moving inward is locally contracting.** -/
theorem exists_ball_dist_inward_le {t : ℝ} (ht : 0 ≤ t) {x₀ : X} (h₀ : t < infDist x₀ S)
    (h₀R : infDist x₀ S < R) : ∃ ε > 0, ∀ x ∈ ball x₀ ε, ∀ x' ∈ ball x₀ ε, ∀ z z',
      IsInward S t x z → IsInward S t x' z' → dist z z' ≤ dist x x' := by
  obtain ⟨i, hi, -⟩ := exists_infDist_carrier_eq hS hX hR hsub hne h₀R
  obtain ⟨g, hg⟩ := hline i
  set s₀ := infDist x₀ S
  have hfree : ∀ y ∈ S, s₀ ≤ dist x₀ y := fun y hy => infDist_le_dist_of_mem hy
  refine ⟨min (s₀ - t) ((R - s₀) / 2), lt_min (by linarith) (by linarith),
    fun x hx x' hx' z z' hz hz' => ?_⟩
  have key : ∀ {x z}, dist x x₀ < min (s₀ - t) ((R - s₀) / 2) → IsInward S t x z →
      x ∈ ball x₀ s₀ ∧ z ∈ ball x₀ s₀ ∧ IsInward (D '' (En i).carrier) t (D x) (D z) := by
    intro x z hx hz
    have hx1 := hx.trans_le (min_le_left _ _)
    have hx2 := hx.trans_le (min_le_right _ _)
    have hxb : x ∈ ball x₀ s₀ := mem_ball.2 (by linarith)
    have hzb : z ∈ ball x₀ s₀ :=
      mem_ball.2 (by linarith [dist_triangle z x x₀, hz.1, dist_comm x z])
    have hxS : infDist x S < R := by
      linarith [infDist_le_infDist_add_dist (x := x) (y := x₀) (s := S)]
    have hzS : infDist z S < R := by linarith [hz.2]
    have hxi : infDist x (En i).carrier < R := by
      linarith [infDist_le_infDist_add_dist (x := x) (y := x₀) (s := (En i).carrier)]
    obtain ⟨j, hj, hj'⟩ := exists_infDist_carrier_eq hS hX hR hsub hne hxS
    obtain rfl := hj' i hxi
    obtain ⟨k, hk, hk'⟩ := exists_infDist_carrier_eq hS hX hR hsub hne hzS
    have hxk : infDist x (En k).carrier < R := by
      linarith [infDist_le_infDist_add_dist (x := x) (y := z) (s := (En k).carrier), hz.1, hz.2]
    obtain rfl := hj' k hxk
    refine ⟨hxb, hzb, ?_, ?_⟩
    · rw [hS.developing.dist_map_of_ball hX hfree hxb hzb, hz.1]
    · rw [infDist_dev_eq hS hX hR hxi, infDist_dev_eq hS hX hR (hk ▸ hzS), hj,
        hk, hz.2]
  obtain ⟨hxb, hzb, h1⟩ := key hx hz
  obtain ⟨hxb', hzb', h1'⟩ := key hx' hz'
  rw [← hS.developing.dist_map_of_ball hX hfree hzb hzb',
    ← hS.developing.dist_map_of_ball hX hfree hxb hxb']
  exact dist_inward_le_of_line hg (fun hc hp hq => (hS.isEnd i).convex_image hX hc hp hq)
    (hS.isEnd i).isClosed_image h1 h1'

/-- **Every point of the tubes is reached** from a point farther out. -/
theorem exists_isInward_of_lt {t : ℝ} (ht : 0 ≤ t) {z : X} (hz : t < infDist z S)
    (hzR : infDist z S + t < R) : ∃ x, IsInward S t x z := by
  obtain ⟨i, hi, -⟩ := exists_infDist_carrier_eq hS hX hR hsub hne (by linarith : infDist z S < R)
  obtain ⟨g, hg⟩ := hline i
  have hinf : ∀ {r}, 0 ≤ r → ∀ θ ζ, infDist (g (fermiPolar r θ ζ)) (D '' (En i).carrier) = r :=
    fun hr θ ζ => by
      rw [hg, range_comp' g fun t => fermiPolar 0 0 t, infDist_image g.isometry,
        infDist_fermiPolar hr]
  obtain ⟨r, θ, ζ, hr, -, hu⟩ := exists_fermiPolar_eq (g⁻¹ (D z))
  have hu' : D z = g (fermiPolar r θ ζ) := by rw [hu, IsometryEquiv.apply_inv_self]
  have hrz : r = infDist z S := by
    rw [← hi, ← infDist_dev_eq hS hX hR (hi.trans_lt (by linarith)), hu', hinf hr]
  have hd : dist (g (fermiPolar (r + t) θ ζ)) (D z) = t := by
    rw [hu', g.dist_eq, dist_fermiPolar, cylCosh, sub_self, sub_self, cosh_zero, cos_zero,
      one_mul, mul_one, ← cosh_sub, add_sub_cancel_left, arcosh_cosh ht]
  have hfree : ∀ y ∈ S, infDist z S ≤ dist z y := fun y hy => infDist_le_dist_of_mem hy
  have hz0 : 0 < infDist z S := ht.trans_lt hz
  obtain ⟨x, hx, hxu⟩ : g (fermiPolar (r + t) θ ζ) ∈ D '' ball z (infDist z S) := by
    rw [hS.developing.image_ball hX hfree hz0, mem_ball, hd]
    exact hz
  have hxz : dist x z = t := by
    rw [← hS.developing.dist_map_of_ball hX hfree hx (mem_ball_self hz0), hxu, hd]
  have hxi : infDist x (En i).carrier < R := by
    linarith [infDist_le_infDist_add_dist (x := x) (y := z) (s := (En i).carrier)]
  have hxS : infDist x S < R := by
    linarith [infDist_le_infDist_add_dist (x := x) (y := z) (s := S)]
  obtain ⟨j, hj, hj'⟩ := exists_infDist_carrier_eq hS hX hR hsub hne hxS
  obtain rfl := hj' i hxi
  exact ⟨x, hxz, by rw [← hj, ← infDist_dev_eq hS hX hR hxi, hxu, hinf (by linarith), hrz]⟩

end Tubes

end RefinedNotions
