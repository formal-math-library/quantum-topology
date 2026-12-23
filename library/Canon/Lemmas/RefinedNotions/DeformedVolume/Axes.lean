/-
The tubes about the singular locus of a cone metric of small angle.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisEnd
import Canon.Lemmas.Hyperbolic.Branched.System

/-!
# The axes of a cone metric of small angle

In the completed universal cover of the smooth part of a complete cone metric with compact singular
locus, the components over the singular locus are lines, the axes.  If the cone angle is small,
they form an end system: about every axis there is a tube of large radius, and the tubes are
disjoint.

## Main definitions

* `RefinedNotions.axes`.

## Main results

* `RefinedNotions.exists_isEndSystem`: **the axes form an end system**.
-/

open Set Metric Filter Topology
open UniformSpace (Completion)

noncomputable section

namespace RefinedNotions

open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] {Sing : Set Y} {π : E → Y}

/-- The components over the singular set. -/
def axes (h : IsLiftCover π) : Set (Set (Completion (LiftedSpace h))) :=
  connectedComponentIn (singularSet h) '' singularSet h

variable {h : IsLiftCover π} [CompleteSpace Y] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E]

/-- **The axes form an end system** if the cone angle is small, with tubes of any radius. -/
theorem exists_isEndSystem (hrange : range π = Singᶜ) (hcompact : IsCompact Sing) {θ R : ℝ}
    (hS : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, C.angle = θ ∧ MeridianFree C π)
    (hR : 10000 ≤ R) (hθ0 : 0 < θ) (hθ : θ ≤ Real.exp (-R) / 10)
    {dev : E → Hyperbolic.UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q')) :
    ∃ (En : axes h → EndData (Completion (LiftedSpace h))) (t₁ : ℝ),
      IsEndSystem (extend dev) (singularSet h) En t₁ ∧ (∀ K, (En K).carrier = K) ∧
        ∀ K, R ≤ (En K).radius (1 / 20) := by
  have hS' : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, MeridianFree C π := fun y hy =>
    (hS y hy).imp fun C hC => hC.2
  obtain ⟨δ, hδ, hsep, -, -⟩ := exists_uniform_separation hrange hS' h hcompact
  have hex : ∀ K : axes h, ∃ x ∈ singularSet h, connectedComponentIn (singularSet h) x = K.1 :=
    fun K => K.2
  choose x hx hxK using hex
  choose τ hτ using fun K => exists_isTurn hrange hS' (hx K)
  -- the size of the displacement
  have h1 : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hπ : θ ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h2 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set A := |Real.sin (θ / 2)| / 2 with hAdef
  have hA : 0 < A := half_pos (abs_pos.2 h2.ne')
  have hA' : A ≤ Real.exp (-R) / 40 := by
    rw [hAdef, abs_of_pos h2]
    linarith [Real.sin_le (half_pos hθ0).le]
  have hhol : ∀ K, ∃ hol, IsEnd (extend dev) (singularSet h)
      ⟨K.1, deckAction h (τ K), hol, A, A⟩ := fun K => by
    obtain ⟨C, hC, hfree⟩ := hS _ ((mem_singularSet_iff hrange).1 (hx K))
    obtain ⟨hol, hol'⟩ := exists_isEnd hrange hS' (hx K) hfree (hC ▸ hπ) hdev (hτ K)
    exact ⟨hol, by rwa [hC, hxK] at hol'⟩
  choose hol hEnd using hhol
  have hcomp : ∀ (K : axes h), ∀ z ∈ K.1, z ∈ singularSet h ∧
      connectedComponentIn (singularSet h) z = K.1 := fun K z hz => by
    rw [← hxK K] at hz ⊢
    exact ⟨connectedComponentIn_subset _ _ hz, (connectedComponentIn_eq hz).symm⟩
  have hsinh : 0 < Real.sinh (δ / 2) := Real.sinh_pos_iff.2 (half_pos hδ)
  have ht₁ : 0 < min (1 / 20) (2 * A * Real.sinh (δ / 2)) := lt_min (by norm_num) (by positivity)
  refine ⟨fun K => ⟨K.1, deckAction h (τ K), hol K, A, A⟩, min (1 / 20) (2 * A * Real.sinh (δ / 2)),
    ⟨isDeveloping_extension (h := h) hdev, hEnd, fun y hy => ⟨⟨_, y, hy, rfl⟩,
      mem_connectedComponentIn hy⟩, fun i j => ?_, ht₁, min_le_left _ _, fun i => ?_, fun i => ?_,
      fun i j hij a ha b hb => ?_⟩, fun K => rfl, fun K => ?_⟩
  · have himg := image_component_deckAction hrange (hx j) (τ i)
    have hτx : deckAction h (τ i) (x j) ∈ singularSet h := by
      rw [← image_deckAction_singularSet hrange (τ i)]
      exact mem_image_of_mem _ (hx j)
    refine ⟨⟨_, _, hτx, rfl⟩, himg.symm.trans (congrArg (deckAction h (τ i) '' ·) (hxK j)), rfl,
      rfl, fun hij hk => hij ?_⟩
    have hk' : connectedComponentIn (singularSet h) (deckAction h (τ i) (x j)) = j.1 :=
      congrArg Subtype.val hk
    have hτ1 : τ i ≠ 1 := fun e => one_ne_zero ((hτ i).zpow_eq_one 1 (by rw [e, one_zpow]))
    have hfix := ((hτ i).mem_zpowers_iff (τ i)).2 (Subgroup.mem_zpowers _)
    have := component_eq_of_image_eq hrange hS' (hx i) hτ1 hfix (hx j) (by rw [himg, hk', hxK])
    rw [hxK, hxK] at this
    exact Subtype.ext this.symm
  · exact hA'.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by norm_num))
  · show A - A ≤ _
    rw [sub_self]
    exact div_nonneg ht₁.le (by norm_num)
  · have hrad : ∀ K : axes h, (⟨K.1, deckAction h (τ K), hol K, A, A⟩ :
        EndData (Completion (LiftedSpace h))).radius (min (1 / 20) (2 * A * Real.sinh (δ / 2))) ≤
          δ / 2 := fun K => by
      refine EndData.radius_le hA hA.le ht₁ ((min_le_right _ _).trans_eq ?_)
      rw [EndData.profile, Real.sinh_eq]
      ring
    by_contra! hlt
    have hd : dist a b < δ := by linarith [hrad i, hrad j]
    obtain ⟨ha1, ha2⟩ := hcomp i a ha
    obtain ⟨hb1, hb2⟩ := hcomp j b hb
    exact hij (Subtype.ext (by rw [← ha2, ← hb2, hsep a ha1 b hb1 hd]))
  · refine EndData.le_radius hA hA.le (by norm_num) ?_
    have e : Real.exp (-R) / 40 * Real.exp R = 1 / 40 := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
    have h3 := mul_le_mul_of_nonneg_right hA' (Real.exp_pos R).le
    rw [e] at h3
    rw [EndData.profile]
    linarith [mul_nonneg hA.le (Real.exp_pos (-R)).le]

end RefinedNotions
