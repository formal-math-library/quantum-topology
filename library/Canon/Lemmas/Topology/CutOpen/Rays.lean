/-
The plane cut open along finitely many rays from the origin.
-/
import Canon.Lemmas.Topology.CutOpen
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The plane cut open along rays

Finitely many rays from the origin cut the plane into sectors.  Each of them is the image of a half
plane under a map that stretches the angles, and the plane cut open along the rays is the disjoint
union of these half planes.

## Main results

* `Topology.exists_isCutOpen_rays`: the plane cut open along rays.
-/

open Set Complex Real Filter Pointwise

namespace Topology

/-- Every point of the circle is met after an angle. -/
theorem exists_mul_circleExp_eq (u v : Circle) : ∃ t ∈ Ioc 0 (2 * π), u * Circle.exp t = v := by
  obtain ⟨t, ht, h⟩ := Circle.periodic_exp.exists_mem_Ioc two_pi_pos (arg (v / u : Circle)) 0
  exact ⟨t, by rwa [zero_add] at ht, by rw [← h, Circle.exp_arg, mul_div_cancel]⟩

/-- From every point of the circle a finite set is met for the first time after an angle. -/
theorem exists_isLeast_angle {F : Set Circle} (hF : F.Finite) (hne : F.Nonempty) (u : Circle) :
    ∃ θ ∈ Ioc 0 (2 * π), u * Circle.exp θ ∈ F ∧ ∀ t ∈ Ioo 0 θ, u * Circle.exp t ∉ F := by
  have hfin : {t ∈ Ioc 0 (2 * π) | u * Circle.exp t ∈ F}.Finite :=
    hF.of_injOn (f := fun t => u * Circle.exp t) (fun t ht => ht.2) fun s hs t ht h =>
      Circle.exp_injOn_Ioc (by simp) hs.1 ht.1 (mul_left_cancel h)
  obtain ⟨φ, hφ, hu⟩ := exists_mul_circleExp_eq u hne.some
  obtain ⟨θ, hθ, hmin⟩ := exists_min_image _ id hfin ⟨φ, hφ, hu ▸ hne.some_mem⟩
  exact ⟨θ, hθ.1, hθ.2, fun t ht h => ht.2.not_ge (hmin t ⟨⟨ht.1, ht.2.le.trans hθ.1.2⟩, h⟩)⟩

/-- Positive multiples of points of the circle. -/
theorem eq_and_eq_of_mul_circle_eq {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) {u v : Circle}
    (h : (r : ℂ) * u = s * v) : r = s ∧ u = v := by
  have hrs : r = s := by
    simpa [abs_of_pos hr, abs_of_nonneg hs, Circle.norm_coe] using congrArg norm h
  subst hrs
  exact ⟨rfl, Circle.ext (mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') h)⟩

/-- **The plane cut open along finitely many rays** is a union of half planes. -/
theorem exists_isCutOpen_rays {F : Set Circle} (hF : F.Finite) (hne : F.Nonempty) :
    ∃ μ : F × {z : ℂ // 0 ≤ z.re} → ℂ,
      IsCutOpen {z : ℂ | ∀ ζ ∈ F, ∀ r : ℝ, 0 ≤ r → z ≠ r * ζ} μ ∧
      (∀ p, 0 < p.2.1.re → ∀ ζ ∈ F, ∀ r : ℝ, 0 ≤ r → μ p ≠ r * ζ) ∧
      ∀ ζ : F, ∃ ζ' : F, (F ≠ {ζ.1} → ζ' ≠ ζ) ∧ ∀ r : ℝ, 0 ≤ r →
        μ (ζ, ⟨-(r * I), by simp⟩) = r * (ζ : Circle) ∧
        μ (ζ, ⟨r * I, by simp⟩) = r * (ζ' : Circle) := by
  have : Finite F := hF
  choose θ hθ hθF hθm using exists_isLeast_angle hF hne
  let α : F × {z : ℂ // 0 ≤ z.re} → ℝ := fun p => θ p.1 * ((arg p.2.1 + π / 2) / π)
  let μ : F × {z : ℂ // 0 ≤ z.re} → ℂ := fun p => ‖p.2.1‖ * (p.1.1 * Circle.exp (α p) : Circle)
  have hμ : ∀ p, ‖μ p‖ = ‖p.2.1‖ := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, norm_real, norm_norm]
  have hα : ∀ p : F × {z : ℂ // 0 ≤ z.re}, 0 < p.2.1.re → α p ∈ Ioo 0 (θ p.1) := fun p hp => by
    have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hp))
    have h₁ : 0 < (arg p.2.1 + π / 2) / π := div_pos (by linarith [h.1]) pi_pos
    have h₂ : (arg p.2.1 + π / 2) / π < 1 := (div_lt_one pi_pos).2 (by linarith [h.2])
    exact ⟨mul_pos (hθ p.1).1 h₁, mul_lt_of_lt_one_right (hθ p.1).1 h₂⟩
  -- the two sides of a sector
  have hlow : ∀ (ζ : F) (r : ℝ) (h : 0 ≤ (-(r * I) : ℂ).re), 0 ≤ r →
      μ (ζ, ⟨-(r * I), h⟩) = r * (ζ : Circle) := fun ζ r h hr => by
    rcases hr.eq_or_lt with rfl | hr
    · simp [μ]
    have ha : arg (-(r * I)) = -(π / 2) := by
      rw [← mul_neg, arg_real_mul _ hr, arg_neg_I]
    simp [μ, α, ha, abs_of_pos hr]
  have hhigh : ∀ (ζ : F) (r : ℝ) (h : 0 ≤ (r * I : ℂ).re), 0 ≤ r →
      μ (ζ, ⟨r * I, h⟩) = r * (ζ * Circle.exp (θ ζ) : Circle) := fun ζ r h hr => by
    rcases hr.eq_or_lt with rfl | hr
    · simp [μ]
    have ha : arg (r * I) = π / 2 := by rw [arg_real_mul _ hr, arg_I]
    simp [μ, α, ha, abs_of_pos hr, pi_ne_zero]
  -- the inside of the sectors
  have hpos : ∀ p : F × {z : ℂ // 0 ≤ z.re}, 0 < p.2.1.re → 0 < ‖p.2.1‖ := fun p hp =>
    norm_pos_iff.2 fun h => by simp [h] at hp
  have hin : ∀ p, 0 < p.2.1.re → ∀ ζ ∈ F, ∀ r : ℝ, 0 ≤ r → μ p ≠ r * ζ :=
    fun p hp ζ hζ r hr h =>
      hθm p.1 _ (hα p hp) ((eq_and_eq_of_mul_circle_eq (hpos p hp) hr h).2 ▸ hζ)
  have hout : ∀ p : F × {z : ℂ // 0 ≤ z.re}, p.2.1.re = 0 →
      p.2.1 = -(‖p.2.1‖ * I) ∨ p.2.1 = ‖p.2.1‖ * I := fun p hp => by
    have h : p.2.1 = p.2.1.im * I := Complex.ext (by simp [hp]) (by simp)
    rcases le_total p.2.1.im 0 with h0 | h0
    · refine .inl (h.trans ?_)
      rw [h]
      simp [abs_of_nonpos h0]
    · refine .inr (h.trans ?_)
      rw [h]
      simp [abs_of_nonneg h0]
  have hpre : μ ⁻¹' {z : ℂ | ∀ ζ ∈ F, ∀ r : ℝ, 0 ≤ r → z ≠ r * ζ} = {p | 0 < p.2.1.re} := by
    refine Subset.antisymm (fun ⟨ζ, w⟩ hp => w.2.lt_of_ne fun h0 => ?_) hin
    rcases hout (ζ, w) h0.symm with h | h
    · exact hp ζ ζ.2 ‖w.1‖ (norm_nonneg _) ((congrArg (fun x => μ (ζ, x)) (Subtype.ext h)).trans
        (hlow ζ _ (h ▸ w.2) (norm_nonneg _)))
    · exact hp _ (hθF ζ) ‖w.1‖ (norm_nonneg _) ((congrArg (fun x => μ (ζ, x))
        (Subtype.ext h)).trans (hhigh ζ _ (h ▸ w.2) (norm_nonneg _)))
  have hinj : InjOn μ {p | 0 < p.2.1.re} := by
    intro p hp q hq h
    wlog hpq : α q ≤ α p generalizing p q
    · exact (this hq hp h.symm (le_of_not_ge hpq)).symm
    obtain ⟨h₁, h₂⟩ := eq_and_eq_of_mul_circle_eq (hpos p hp) (norm_nonneg _) h
    have h₃ : p.1.1 * Circle.exp (α p - α q) = q.1 := by
      rw [Circle.exp_sub, mul_div_assoc', h₂, mul_div_cancel_right]
    have h₄ : α p = α q := (hpq.eq_or_lt).elim Eq.symm fun hlt => absurd (h₃ ▸ q.1.2)
      (hθm p.1 _ ⟨sub_pos.2 hlt, (sub_lt_self _ (hα q hq).1).trans (hα p hp).2⟩)
    have h₅ : p.1 = q.1 := Subtype.ext (by simpa [h₄] using h₃)
    refine Prod.ext h₅ (Subtype.ext (ext_norm_arg h₁ ?_))
    have h₆ : (arg p.2.1 + π / 2) / π = (arg q.2.1 + π / 2) / π :=
      mul_left_cancel₀ (hθ p.1).1.ne' (h₄.trans (by rw [h₅]))
    exact add_right_cancel ((div_left_inj' pi_ne_zero).1 h₆)
  have hcont : Continuous μ := by
    refine continuous_prod_of_discrete_left.2 fun ζ => continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w.1 = 0
    · rw [ContinuousAt, show μ (ζ, w) = 0 by simp [μ, hw], tendsto_zero_iff_norm_tendsto_zero]
      simp only [hμ]
      exact (continuous_norm.comp continuous_subtype_val).tendsto' _ _ (by simp [hw])
    · have ha : ContinuousAt (fun w : {z : ℂ // 0 ≤ z.re} => arg w.1) w :=
        (continuousAt_arg (mem_slitPlane_iff.2 (w.2.eq_or_lt.elim
          (fun h => .inr fun h' => hw (Complex.ext h.symm h')) .inl))).comp
            continuous_subtype_val.continuousAt
      have he : ContinuousAt (fun w => Circle.exp (α (ζ, w))) w :=
        Circle.exp.continuous.continuousAt.comp
          (continuousAt_const.mul ((ha.add continuousAt_const).div_const π))
      exact (continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).continuousAt.mul
        (continuous_subtype_val.continuousAt.comp (continuousAt_const.mul he))
  have hfib : ∀ z, (μ ⁻¹' {z}).Finite := fun z => by
    have h₁ : (μ ⁻¹' {z} ∩ {p | 0 < p.2.1.re}).Finite := Subsingleton.finite fun p hp q hq =>
      hinj hp.2 hq.2 (hp.1.trans hq.1.symm)
    have h₂ := (finite_univ (α := F)).prod ((toFinite {-(‖z‖ * I), ‖z‖ * I}).preimage
      (Subtype.val_injective (p := fun z : ℂ => 0 ≤ z.re)).injOn)
    refine (h₁.union h₂).subset fun p hp => ?_
    rcases p.2.2.eq_or_lt with h | h
    · have h' := hout p h.symm
      rw [← hμ, show μ p = z from hp] at h'
      exact .inr ⟨trivial, h'⟩
    · exact .inl ⟨hp, h⟩
  have hsurj : SurjOn μ {p | 0 < p.2.1.re} {z : ℂ | ∀ ζ ∈ F, ∀ r : ℝ, 0 ≤ r → z ≠ r * ζ} := by
    intro z hz
    have hz₀ : 0 < ‖z‖ := norm_pos_iff.2 (by simpa using hz _ hne.some_mem 0 le_rfl)
    have hzu : z = ‖z‖ * Circle.exp (arg z) := by simp
    obtain ⟨t, ht, ht', hmin⟩ := exists_isLeast_angle hF.inv hne.inv (Circle.exp (arg z))⁻¹
    obtain ⟨ζ, hζ, hζt⟩ : ∃ ζ ∈ F, ζ * Circle.exp t = Circle.exp (arg z) :=
      ⟨_, ht', by rw [mul_inv, inv_inv, inv_mul_cancel_right]⟩
    have htθ : t < θ ζ := by
      by_contra! hle
      rcases hle.eq_or_lt with e | hlt
      · exact hz _ (hζt ▸ e ▸ hθF ζ) _ (norm_nonneg z) hzu
      · refine hmin (t - θ ζ) ⟨sub_pos.2 hlt, sub_lt_self _ (hθ ζ).1⟩ (mem_inv.2 ?_)
        rw [mul_inv, inv_inv, ← Circle.exp_neg, neg_sub, Circle.exp_sub, ← hζt, mul_assoc,
          mul_div_cancel]
        exact hθF ζ
    -- the preimage
    have hβ : |π * (t / θ ζ) - π / 2| < π / 2 := by
      have h₁ : 0 < t / θ ζ := div_pos ht.1 (hθ ζ).1
      have h₂ : t / θ ζ < 1 := (div_lt_one (hθ ζ).1).2 htθ
      rw [abs_lt]
      constructor <;> nlinarith [pi_pos]
    set β := π * (t / θ ζ) - π / 2 with hβdef
    have hw : arg (‖z‖ * Circle.exp β) = β := by
      rw [arg_real_mul _ hz₀, Circle.arg_exp] <;> linarith [abs_lt.1 hβ, pi_pos]
    have hre : 0 < (‖z‖ * Circle.exp β : ℂ).re :=
      (abs_arg_lt_pi_div_two_iff.1 (hw.symm ▸ hβ)).resolve_right (by simp [hz₀.ne'])
    have hαt : α (⟨ζ, hζ⟩, ⟨_, hre.le⟩) = t := by
      change θ ζ * ((arg (‖z‖ * Circle.exp β) + π / 2) / π) = t
      rw [hw, hβdef, sub_add_cancel, mul_div_cancel_left₀ _ pi_ne_zero,
        mul_div_cancel₀ _ (hθ ζ).1.ne']
    refine ⟨(⟨ζ, hζ⟩, ⟨_, hre.le⟩), hre, ?_⟩
    change (‖(‖z‖ * Circle.exp β : ℂ)‖ : ℂ) * (ζ * Circle.exp (α _) : Circle) = z
    rw [hαt, hζt, norm_mul, norm_real, norm_norm, Circle.norm_coe, mul_one, ← hzu]
  refine ⟨μ, ⟨?_, hfib, ⟨fun _ h => h, hpre ▸ hinj, hpre ▸ hsurj⟩, ?_,
    fun p V hV => ?_⟩, hin, fun ζ => ⟨⟨_, hθF ζ⟩, fun h e => h ?_, fun r hr =>
      ⟨hlow ζ r _ hr, hhigh ζ r _ hr⟩⟩⟩
  · refine isProperMap_of_comp_of_t2 hcont continuous_norm ?_
    have hnorm : IsProperMap (norm : ℂ → ℝ) := isProperMap_iff_tendsto_cocompact.2
      ⟨continuous_norm, tendsto_norm_cocompact_atTop.mono_right atTop_le_cocompact⟩
    rw [show norm ∘ μ = norm ∘ Subtype.val ∘ Prod.snd from funext hμ]
    have hcl : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const continuous_re
    exact hnorm.comp (hcl.isClosedEmbedding_subtypeVal.isProperMap.comp
      isProperMap_snd_of_compactSpace)
  · rw [hpre]
    refine fun p => mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    have hq : 0 < (p.2.1 + (ε / 2 : ℝ)).re := by
      rw [add_re, ofReal_re]
      exact add_pos_of_nonneg_of_pos p.2.2 (half_pos hε)
    refine ⟨(p.1, ⟨_, hq.le⟩), hεV ?_, hq⟩
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Subtype.dist_eq, dist_self_add_left, norm_real,
      norm_of_nonneg (half_pos hε).le]
    exact max_lt hε (half_lt_self hε)
  · obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨{p.1} ×ˢ Metric.ball p.2 ε, prod_mem_nhds (by simp) (Metric.ball_mem_nhds _ hε), ?_, ?_⟩
    · rintro q ⟨hq₁, hq₂⟩
      refine hεV ?_
      rw [Metric.mem_ball, Prod.dist_eq, hq₁, dist_self]
      exact max_lt hε hq₂
    · have h : {p.1} ×ˢ Metric.ball p.2 ε ∩ {p : F × {z : ℂ // 0 ≤ z.re} | 0 < p.2.1.re} =
          {p.1} ×ˢ (Metric.ball p.2 ε ∩ {w | 0 < w.1.re}) := by
        ext
        simp [and_assoc]
      rw [hpre, h]
      refine isPreconnected_singleton.prod (IsInducing.subtypeVal.isPreconnected_image.1 ?_)
      convert! ((convex_ball p.2.1 ε).inter (convex_halfSpace_re_gt 0)).isPreconnected using 1
      ext w
      exact ⟨fun ⟨v, hv, h⟩ => h ▸ hv, fun h => ⟨⟨w, show 0 ≤ w.re from le_of_lt h.2⟩, h, rfl⟩⟩
  · have h2 : θ ζ = 2 * π := Circle.exp_injOn_Ioc (by simp) (hθ ζ) ⟨two_pi_pos, le_rfl⟩
      (by simpa using congrArg Subtype.val e)
    refine Subset.antisymm (fun v hv => ?_) (singleton_subset_iff.2 ζ.2)
    obtain ⟨t, ht, rfl⟩ := exists_mul_circleExp_eq ζ v
    rcases ht.2.eq_or_lt with rfl | h
    · simp
    · exact absurd hv (hθm ζ t ⟨ht.1, h2 ▸ h⟩)

end Topology
