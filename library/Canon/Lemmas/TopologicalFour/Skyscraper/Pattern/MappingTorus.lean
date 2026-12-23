/-
A cylinder over a disc with its ends glued by a homeomorphism fixed on the rim is a solid torus.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Gluing the ends of a cylinder

* `TopologicalFour.Skyscraper.exists_homeomorph_of_fibres_eq`: two surjections of a compact space
  with the same fibres differ by a homeomorphism.
* `TopologicalFour.Skyscraper.exists_alexanderIsotopy`: the Alexander isotopy of a homeomorphism
  of the closed unit ball that fixes the sphere.
* `TopologicalFour.Skyscraper.exists_mappingTorus_trivialisation`: the cylinder over the ball with
  its ends glued by such a homeomorphism is the ball times the circle, the angle being twice the
  height and the sphere times the interval mapped straight.
-/

open Set Metric Function Filter
open scoped Real Topology

noncomputable section

namespace TopologicalFour.Skyscraper

/-- Two continuous surjections of a compact space onto Hausdorff spaces with the same fibres
differ by a homeomorphism. -/
theorem exists_homeomorph_of_fibres_eq {P Y Z : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] {f : P → Y} {g : P → Z}
    (hf : Continuous f) (hg : Continuous g) (hfs : Surjective f) (hgs : Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) : ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  have hgf : ∀ x, g (surjInv hfs (f x)) = g x := fun x => (h _ _).1 (surjInv_eq hfs _)
  have hq : Topology.IsQuotientMap f := Topology.IsQuotientMap.of_surjective_continuous hfs hf
  have hc : Continuous (g ∘ surjInv hfs) := by
    rw [hq.continuous_iff]
    exact hg.congr fun x => (hgf x).symm
  have : CompactSpace Y := hfs.compactSpace hf
  have hi : Bijective (g ∘ surjInv hfs) := by
    refine ⟨fun y y' hy => ?_, fun z => ?_⟩
    · have := (h _ _).2 hy
      rwa [surjInv_eq hfs, surjInv_eq hfs] at this
    · obtain ⟨x, rfl⟩ := hgs z
      exact ⟨f x, hgf x⟩
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hi), hgf⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A homeomorphism of the closed unit ball that fixes the sphere is joined to the identity by
such homeomorphisms, continuously in the parameter; they are constant before `0` and after `1`. -/
theorem exists_alexanderIsotopy (h : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hfix : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → h x = x) :
    ∃ g : ℝ → closedBall (0 : E) 1 → closedBall (0 : E) 1,
      Continuous (fun p : ℝ × closedBall (0 : E) 1 => g p.1 p.2) ∧ (∀ t, Bijective (g t)) ∧
      (∀ t ≤ 0, g t = id) ∧ (∀ t, 1 ≤ t → g t = h) ∧
      ∀ t (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 → g t x = x := by
  classical
  -- a map of the ball, extended by the identity
  set ext : (closedBall (0 : E) 1 → closedBall (0 : E) 1) → E → E := fun f x =>
    if hx : x ∈ closedBall (0 : E) 1 then (f ⟨x, hx⟩ : E) else x with hext
  have hfix' : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → h.symm x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx]
    exact h.symm_apply_apply x
  have hext1 : ∀ (f : closedBall (0 : E) 1 → closedBall (0 : E) 1),
      (∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x) → ∀ x, 1 ≤ ‖x‖ → ext f x = x := by
    intro f hf x hx
    by_cases hm : x ∈ closedBall (0 : E) 1
    · simp only [hext, dif_pos hm]
      exact congrArg Subtype.val (hf ⟨x, hm⟩ (le_antisymm (mem_closedBall_zero_iff.1 hm) hx))
    · simp only [hext, dif_neg hm]
  have hextle : ∀ f x, ‖x‖ ≤ 1 → ‖ext f x‖ ≤ 1 := fun f x hx => by
    simp only [hext, dif_pos (mem_closedBall_zero_iff.2 hx)]
    exact mem_closedBall_zero_iff.1 (f _).2
  have hextc : ∀ (f : closedBall (0 : E) 1 → closedBall (0 : E) 1), Continuous f →
      (∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x) → Continuous (ext f) := by
    intro f hf hf1
    rw [← continuousOn_univ, show (univ : Set E) = closedBall 0 1 ∪ {x | 1 ≤ ‖x‖} by
      ext x; simpa using le_total ‖x‖ 1]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp hf).congr fun x => by
        simp only [Set.domRestrict_apply, Function.comp_apply, hext, dif_pos x.2, Subtype.coe_eta]
    · exact continuousOn_id.congr fun x hx => hext1 f hf1 x hx
  have hextinv : ∀ f f' : closedBall (0 : E) 1 → closedBall (0 : E) 1, LeftInverse f' f →
      ∀ x, ext f' (ext f x) = x := fun f f' hff x => by
    by_cases hm : x ∈ closedBall (0 : E) 1
    · simp only [hext, dif_pos hm, dif_pos (f ⟨x, hm⟩).2, Subtype.coe_eta, hff ⟨x, hm⟩]
    · simp only [hext, dif_neg hm]
  -- the scaled map
  set sc : (E → E) → ℝ → E → E := fun F t x => if t ≤ 0 then x else t • F (t⁻¹ • x) with hsc
  set cl : ℝ → ℝ := fun t => max 0 (min t 1) with hcl
  have hcl0 : ∀ t, 0 ≤ cl t := fun t => le_max_left _ _
  have hcl1 : ∀ t, cl t ≤ 1 := fun t => max_le zero_le_one (min_le_right _ _)
  have hscle : ∀ f t x, 0 ≤ t → t ≤ 1 → ‖x‖ ≤ 1 →
      (∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x) → ‖sc (ext f) t x‖ ≤ 1 := by
    intro f t x ht0 ht1 hx hf
    simp only [hsc]
    split_ifs with ht
    · exact hx
    · rw [norm_smul, Real.norm_of_nonneg ht0]
      rcases le_total ‖t⁻¹ • x‖ 1 with h1 | h1
      · exact le_trans (mul_le_of_le_one_right ht0 (hextle f _ h1)) ht1
      · rw [hext1 f hf _ h1, norm_smul, norm_inv, Real.norm_of_nonneg ht0,
          ← mul_assoc, mul_inv_cancel₀ (lt_of_not_ge ht).ne', one_mul]
        exact hx
  have hscc : ∀ F : E → E, Continuous F → (∀ x, 1 ≤ ‖x‖ → F x = x) →
      (∀ x, ‖x‖ ≤ 1 → ‖F x‖ ≤ 1) → Continuous fun p : ℝ × E => sc F p.1 p.2 := by
    intro F hF hF1 hFle
    refine continuous_iff_continuousAt.2 fun p => ?_
    rcases lt_trichotomy p.1 0 with hp | hp | hp
    · refine continuousAt_snd.congr (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_fst continuous_const).mem_nhds hp) fun q hq => ?_)
      simp only [hsc, mem_ofPred_eq] at hq ⊢
      rw [if_pos (le_of_lt hq)]
    · have key : ∀ q : ℝ × E, ‖sc F q.1 q.2 - q.2‖ ≤ 2 * |q.1| := fun q => by
        simp only [hsc]
        split_ifs with hq
        · simp
        have hq' : 0 < q.1 := lt_of_not_ge hq
        rw [abs_of_pos hq']
        rcases le_total 1 ‖q.1⁻¹ • q.2‖ with h1 | h1
        · rw [hF1 _ h1, smul_inv_smul₀ hq'.ne', sub_self, norm_zero]; positivity
        · calc ‖q.1 • F (q.1⁻¹ • q.2) - q.2‖
              = ‖q.1 • (F (q.1⁻¹ • q.2) - q.1⁻¹ • q.2)‖ := by
                rw [smul_sub, smul_inv_smul₀ hq'.ne']
            _ ≤ q.1 * 2 := by
                rw [norm_smul, Real.norm_of_nonneg hq'.le]
                refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hq'.le
                linarith [hFle _ h1]
            _ = 2 * q.1 := mul_comm _ _
      have hpp : sc F p.1 p.2 = p.2 := by simp [hsc, hp]
      show Tendsto _ (𝓝 p) (𝓝 (sc F p.1 p.2))
      rw [hpp]
      have h0 : Tendsto (fun q : ℝ × E => sc F q.1 q.2 - q.2) (𝓝 p) (𝓝 0) :=
        squeeze_zero_norm key (by
          simpa [hp] using ((continuous_fst.abs.const_mul (2 : ℝ)).tendsto p))
      simpa using h0.add (continuous_snd.tendsto p)
    · have hc : ContinuousAt (fun q : ℝ × E => q.1 • F (q.1⁻¹ • q.2)) p :=
        continuousAt_fst.smul (hF.continuousAt.comp
          ((continuousAt_fst.inv₀ hp.ne').smul continuousAt_snd))
      refine hc.congr (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_fst).mem_nhds hp) fun q hq => ?_)
      simp only [hsc, mem_ofPred_eq] at hq ⊢
      rw [if_neg (not_le.2 hq)]
  set g : ℝ → closedBall (0 : E) 1 → closedBall (0 : E) 1 := fun t x =>
    ⟨sc (ext h) (cl t) x, mem_closedBall_zero_iff.2
      (hscle h _ x (hcl0 t) (hcl1 t) (mem_closedBall_zero_iff.1 x.2) hfix)⟩ with hg
  refine ⟨g, ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun t x hx => ?_⟩
  · exact ((hscc _ (hextc h h.continuous hfix) (hext1 h hfix) (hextle h)).comp
      (((continuous_const.max (continuous_fst.min continuous_const))).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · refine ⟨LeftInverse.injective (g := fun x => ⟨sc (ext h.symm) (cl t) x,
      mem_closedBall_zero_iff.2 (hscle _ _ x (hcl0 t) (hcl1 t) (mem_closedBall_zero_iff.1 x.2)
        hfix')⟩) fun x => Subtype.ext ?_, fun y => ⟨⟨sc (ext h.symm) (cl t) y,
      mem_closedBall_zero_iff.2 (hscle _ _ y (hcl0 t) (hcl1 t) (mem_closedBall_zero_iff.1 y.2)
        hfix')⟩, Subtype.ext ?_⟩⟩
    · simp only [hg, hsc]
      split_ifs with h0
      · rfl
      · rw [inv_smul_smul₀ (lt_of_not_ge h0).ne', hextinv h h.symm h.symm_apply_apply,
          smul_inv_smul₀ (lt_of_not_ge h0).ne']
    · simp only [hg, hsc]
      split_ifs with h0
      · rfl
      · rw [inv_smul_smul₀ (lt_of_not_ge h0).ne', hextinv h.symm h h.apply_symm_apply,
          smul_inv_smul₀ (lt_of_not_ge h0).ne']
  · funext x
    refine Subtype.ext ?_
    simp [hg, hsc, hcl, ht]
  · funext x
    refine Subtype.ext ?_
    simp only [hg, hsc, show cl t = 1 by simp [hcl, min_eq_right ht], not_le.2 zero_lt_one,
      if_false, inv_one, one_smul, hext, dif_pos x.2, Subtype.coe_eta]
  · refine Subtype.ext ?_
    simp only [hg, hsc]
    split_ifs with h0
    · rfl
    have h1 : 1 ≤ ‖(cl t)⁻¹ • (x : E)‖ := by
      rw [norm_smul, hx, mul_one, norm_inv, Real.norm_of_nonneg (hcl0 t)]
      exact (one_le_inv₀ (lt_of_not_ge h0)).2 (hcl1 t)
    rw [hext1 h hfix _ h1, smul_inv_smul₀ (lt_of_not_ge h0).ne']

/-- The cylinder over the closed ball with its ends glued by a homeomorphism `h` fixing the
sphere is the ball times the circle: a map, continuous everywhere, that is onto from the cylinder,
identifies there exactly `(h x, 0)` with `(x, π)`, has twice the height as angle and is straight on
the sphere. -/
theorem exists_mappingTorus_trivialisation (h : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hfix : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → h x = x) :
    ∃ Ψ : closedBall (0 : E) 1 × ℝ → Circle × closedBall (0 : E) 1, Continuous Ψ ∧
      (∀ q, ∃ p, p.2 ∈ Icc 0 π ∧ Ψ p = q) ∧ (∀ p, (Ψ p).1 = Circle.exp (2 * p.2)) ∧
      (∀ p : closedBall (0 : E) 1 × ℝ, ‖(p.1 : E)‖ = 1 → (Ψ p).2 = p.1) ∧
      ∀ p q, p.2 ∈ Icc 0 π → q.2 ∈ Icc 0 π → (Ψ p = Ψ q ↔ p = q ∨
        (p.2 = 0 ∧ q.2 = π ∧ p.1 = h q.1) ∨ (q.2 = 0 ∧ p.2 = π ∧ q.1 = h p.1)) := by
  obtain ⟨g, hgc, hgb, hg0, hg1, hgfix⟩ := exists_alexanderIsotopy h hfix
  have hat : ∀ p : closedBall (0 : E) 1 × ℝ, p.2 = 0 → g (p.2 / π) p.1 = p.1 := fun p hp => by
    rw [hp, zero_div, hg0 0 le_rfl]; rfl
  have hat' : ∀ p : closedBall (0 : E) 1 × ℝ, p.2 = π → g (p.2 / π) p.1 = h p.1 := fun p hp => by
    rw [hp, div_self Real.pi_ne_zero, hg1 1 le_rfl]
  refine ⟨fun p => (Circle.exp (2 * p.2), g (p.2 / π) p.1), ?_, fun q => ?_, fun p => rfl,
    fun p hp => hgfix _ _ hp, fun p q hp hq => ⟨fun he => ?_, ?_⟩⟩
  · exact (Circle.exp.continuous.comp (continuous_const.mul continuous_snd)).prodMk
      (hgc.comp ((continuous_snd.div_const π).prodMk continuous_fst))
  · obtain ⟨x, hx⟩ := Circle.exp_surjective q.1
    set t := toIcoMod Real.two_pi_pos 0 x with ht
    have hmem : t ∈ Ico 0 (2 * π) := by simpa [ht] using toIcoMod_mem_Ico Real.two_pi_pos 0 x
    obtain ⟨y, hy⟩ := (hgb (t / 2 / π)).2 q.2
    refine ⟨(y, t / 2), ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, ?_⟩
    refine Prod.ext ?_ hy
    show Circle.exp (2 * (t / 2)) = _
    rw [mul_div_cancel₀ t two_ne_zero, ht, ← hx]
    refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 x, ?_⟩
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst he)
    have h2 : g (p.2 / π) p.1 = g (q.2 / π) q.1 := congrArg Prod.snd he
    have hm' : p.2 = q.2 + m * π := by linarith
    have hm1 : -1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 1 := by
      constructor <;> nlinarith [hp.1, hp.2, hq.1, hq.2, Real.pi_pos]
    have hm2 : m = -1 ∨ m = 0 ∨ m = 1 := by
      have a : -1 ≤ m := by exact_mod_cast hm1.1
      have b : m ≤ 1 := by exact_mod_cast hm1.2
      omega
    rcases hm2 with rfl | rfl | rfl <;> push_cast at hm'
    · obtain ⟨hp0, hq0⟩ : p.2 = 0 ∧ q.2 = π := ⟨by linarith [hp.1, hq.2], by linarith [hp.1, hq.2]⟩
      rw [hat p hp0, hat' q hq0] at h2
      exact Or.inr (Or.inl ⟨hp0, hq0, h2⟩)
    · have h3 : p.2 = q.2 := by linarith
      rw [h3] at h2
      exact Or.inl (Prod.ext ((hgb _).1 h2) h3)
    · obtain ⟨hq0, hp0⟩ : q.2 = 0 ∧ p.2 = π := ⟨by linarith [hq.1, hp.2], by linarith [hq.1, hp.2]⟩
      rw [hat' p hp0, hat q hq0] at h2
      exact Or.inr (Or.inr ⟨hq0, hp0, h2.symm⟩)
  · rintro (rfl | ⟨hp0, hq0, hx⟩ | ⟨hq0, hp0, hx⟩)
    · rfl
    · refine Prod.ext ?_ ?_
      · show Circle.exp (2 * p.2) = Circle.exp (2 * q.2)
        rw [hp0, hq0, mul_zero, Circle.exp_zero, Circle.exp_two_pi]
      · show g (p.2 / π) p.1 = g (q.2 / π) q.1
        rw [hat p hp0, hat' q hq0, hx]
    · refine Prod.ext ?_ ?_
      · show Circle.exp (2 * p.2) = Circle.exp (2 * q.2)
        rw [hp0, hq0, mul_zero, Circle.exp_zero, Circle.exp_two_pi]
      · show g (p.2 / π) p.1 = g (q.2 / π) q.1
        rw [hat' p hp0, hat q hq0, hx]

end TopologicalFour.Skyscraper
