/-
The universal cover of the smooth part of a cone metric along a hyperbolic link.
-/
import Canon.Hyperbolic.ConeManifold
import Canon.Lemmas.Hyperbolic.Branched.AxisEnd
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.GroupFacts

/-!
# The universal cover of the smooth part of a cone metric

Let the complement of a closed subset `K` carry a complete hyperbolic structure, and let the whole
space carry a cone metric with singular locus `K` and cone angle less than `2π`.  Hyperbolic space
is then the universal cover of the smooth part, and since the covering group has no torsion, the
meridians have infinite order.

## Main results

* `RefinedNotions.isLiftCover_coverMap`: the projection of the complete structure unrolls the metric.
* `RefinedNotions.exists_meridianFree`: **meridians have infinite order**.
-/

open Set Metric Filter Topology

noncomputable section

namespace RefinedNotions

open Hyperbolic Hyperbolic.Branched Hyperbolic.InfiniteCone Hyperbolic.ConeModel

variable {N : Type*} [MetricSpace N] {K : Set N} {θ : ℝ} (S : CompleteStructure ↥Kᶜ)

/-- The universal cover of the complement, as a map to the whole space. -/
def coverMap (p : Hyperbolic.UpperHalfSpace) : N := S.proj p

/-- The image of the universal cover is the complement. -/
theorem range_coverMap : range (coverMap S) = Kᶜ := by
  rw [show coverMap S = Subtype.val ∘ S.proj from rfl, range_comp, S.proj_surj.range_eq,
    image_univ, Subtype.range_coe]

/-- The projection of the complete structure unrolls the smooth part of a cone metric. -/
theorem isLiftCover_coverMap (hK : IsClosed K) (hN : IsConeManifold N K fun _ => θ) :
    IsLiftCover (coverMap S) where
  isCoveringMapOn := by
    have hι : IsOpenEmbedding (Subtype.val : ↥Kᶜ → N) := hK.isOpen_compl.isOpenEmbedding_subtypeVal
    rw [show coverMap S = Subtype.val ∘ S.proj from rfl, range_comp, S.proj_surj.range_eq,
      image_univ]
    refine IsCoveringMapOn.of_isCoveringMap_subtype hι.isOpen_range
      (fun x => mem_range_self (S.proj x)) ?_
    exact S.proj_isCoveringMap.homeomorph_comp hι.isEmbedding.toHomeomorph
  continuous := continuous_subtype_val.comp S.proj_continuous
  isOpen_range := by rw [range_coverMap]; exact hK.isOpen_compl
  smooth p := hN.1 _ (S.proj p).2
  joined p q := PathConnectedSpace.joined p q

variable {S} in
/-- A meridian of cone angle less than `2π` has infinite order. -/
theorem meridianFree_coverMap (h : IsLiftCover (coverMap S)) {y : N} (C : AxisChart N K y)
    (hC : C.angle < 2 * Real.pi) : MeridianFree C (coverMap S) := by
  intro c hc hπ k hk
  by_contra hk0
  set r := C.radius / 2
  have hr : 0 < r := half_pos C.radius_pos
  -- lifts of the circle with one common value are equal
  have hlift : ∀ f g : ℝ → Hyperbolic.UpperHalfSpace, Continuous f → Continuous g →
      (∀ t, coverMap S (f t) = coverMap S (g t)) → f 0 = g 0 → f = g := fun f g hf hg he h0 =>
    S.proj_isCoveringMap.eq_of_comp_eq hf hg (funext fun t => Subtype.ext (he t)) 0 h0
  have hshift : ∀ t, ofPolar r (t + C.angle) 0 hr.le = shift C.angle (ofPolar r t 0 hr.le) :=
    fun t => by
      rw [shift_apply]
      simp [ofPolar, hr.ne']
  have hper : ∀ t, coverMap S (c (t + C.angle)) = coverMap S (c t) := fun t => by
    rw [hπ, hπ, hshift, C.fold_shift]
  obtain ⟨γ, hγ, hγ0⟩ := S.proj_eq_iff_exists_mem.1 (Subtype.ext (hper 0).symm)
  have hγc : ∀ t, γ (c t) = c (t + C.angle) := fun t => congrFun
    (hlift (fun t => γ (c t)) (fun t => c (t + C.angle)) (γ.continuous.comp hc)
      (hc.comp (continuous_add_const _)) (fun t => by
        rw [hper, coverMap, coverMap, S.proj_apply_of_mem hγ]) hγ0) t
  have hpow : ∀ (k : ℤ) (t : ℝ), (γ ^ k) (c t) = c (t + k * C.angle) := fun k => by
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [zpow_add_one, IsometryEquiv.mul_apply, hγc, ih]
      congr 1
      push_cast
      ring
    | pred k ih =>
      intro t
      have h1 := ih (t - C.angle)
      have h2 := hγc (t - C.angle)
      rw [sub_add_cancel] at h2
      rw [zpow_sub_one, IsometryEquiv.mul_apply, ← h2, IsometryEquiv.inv_apply_self, h1]
      congr 1
      push_cast
      ring
  have hγ1 : γ = 1 := by
    by_contra hne
    have h1 : γ ^ k = 1 := S.free _ (S.Γ.zpow_mem hγ k) (c 0) (by rw [hpow, zero_add, hk])
    refine S.pow_ne_one (g := ⟨γ, hγ⟩) (fun e => hne (congrArg Subtype.val e))
      (Int.natAbs_ne_zero.2 hk0) (pow_natAbs_eq_one.2 (Subtype.ext ?_))
    rw [SubgroupClass.coe_zpow]
    exact h1
  -- the developing map turns through the cone angle
  obtain ⟨s, hs, hs0⟩ := exists_isAxisSheet h (range_coverMap S) (circle_mem_punctured C 0) (hπ 0)
  obtain ⟨dev, hdev⟩ := exists_dev h
  obtain ⟨g, hg⟩ := hs.exists_dev_eq hdev
  have hsc : (fun t => s (ofPolar r t 0 hr.le)) = c := hlift _ _
    (hs.continuousOn.comp_continuous (continuousOn_univ.1 (continuousOn_ofPolar
      (fun _ => hr.le) continuousOn_const continuousOn_id continuousOn_const))
      (circle_mem_punctured C)) hc
    (fun t => by rw [hs.proj_eq _ (circle_mem_punctured C t), hπ]) hs0
  have h1 := hg _ (circle_mem_punctured C C.angle)
  have h2 := hg _ (circle_mem_punctured C 0)
  rw [show s (ofPolar (C.radius / 2) C.angle 0 (half_pos C.radius_pos).le) = c C.angle from
    congrFun hsc _, ← zero_add C.angle, ← hγc, hγ1, IsometryEquiv.coe_one, id,
    ← show s (ofPolar (C.radius / 2) 0 0 (half_pos C.radius_pos).le) = c 0 from congrFun hsc 0, h2]
    at h1
  have h3 := sinh_half_dist_fermiPolar_add hr.le 0 0 C.angle
  have h4 := g.injective h1
  simp only [toHalfSpace, ofPolar, (half_pos C.radius_pos).ne', if_false] at h4
  rw [← show fermiPolar r 0 0 = fermiPolar r (0 + C.angle) 0 from h4, dist_self, zero_div,
    Real.sinh_zero, eq_comm, mul_eq_zero, abs_eq_zero] at h3
  exact (h3.resolve_right (Real.sinh_pos_iff.2 hr).ne').not_gt
    (Real.sin_pos_of_pos_of_lt_pi (half_pos C.angle_pos) (by linarith))

/-- **Meridians have infinite order**: about each singular point there is an axis chart. -/
theorem exists_meridianFree (hK : IsClosed K) (hN : IsConeManifold N K fun _ => θ)
    (hθ : θ < 2 * Real.pi) {y : N} (hy : y ∈ K) :
    ∃ C : AxisChart N K y, C.angle = θ ∧ MeridianFree C (coverMap S) := by
  obtain ⟨C, hC⟩ := exists_axisChart (hN.2 y hy).1 hy (hN.2 y hy).2
  exact ⟨C, hC, meridianFree_coverMap (isLiftCover_coverMap S hK hN) C (by rwa [hC])⟩

end RefinedNotions
