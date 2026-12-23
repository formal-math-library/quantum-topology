/-
Mapping classes of the thrice marked plane that vanish when the middle point is forgotten.
-/
import Canon.Lemmas.Surface.ThreePointPlane.Section
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The kernel of forgetting the middle one of three marked points

A diffeomorphism of the plane fixing `0` which is isotopic to the identity by an isotopy fixing
`-1` and `1` moves `0` along a loop in the twice punctured plane.  Correcting the isotopy by the
section over the half of the cover in which the track lies gives a class in the mapping class
group of the three points, which changes only when the track passes from one half to the other,
and then by the transition class of the strip in which it passes.  So the class lies in every
subgroup that contains the two transition classes at `-2` and `2`.

## Main results

* `Surface.ThreePointPlane.correctClass_eq_of_track`: the class is constant along a stretch.
* `Surface.ThreePointPlane.mk_mem_of_family`: the generation theorem.
-/

open Complex Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.ThreePointPlane

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)

/-- A member of `restGroup o` that fixes `0` preserves the three points. -/
theorem mem_diffeoGroup_points {g : ℂ ≃ₜ ℂ} (hg : g ∈ restGroup o) (h0 : g 0 = 0) :
    g ∈ diffeoGroup o points := by
  refine ⟨hg.1.1, ?_⟩
  have hfix : ∀ p ∈ points, g p = p := by
    rintro p (rfl | rfl | rfl)
    · exact hg.2 _ (Or.inl rfl)
    · exact h0
    · exact hg.2 _ (Or.inr rfl)
  exact (image_congr hfix).trans (image_id' _)

/-- A member of `restGroup o` moved back to fix `0` by the section at the image of `0`. -/
def correct (σ : Bool) (g : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ := (sectionMap σ (g 0))⁻¹ * g

/-- The corrected map fixes `0`. -/
theorem correct_zero {σ : Bool} {g : ℂ ≃ₜ ℂ} (h : g 0 ∈ domain σ) : correct σ g 0 = 0 := by
  show (sectionMap σ (g 0)).symm (g 0) = 0
  rw [Homeomorph.symm_apply_eq, sectionMap_zero_apply h]

/-- The corrected map preserves the three points. -/
theorem correct_mem {σ : Bool} {g : ℂ ≃ₜ ℂ} (hg : g ∈ restGroup o) (h : g 0 ∈ domain σ) :
    correct σ g ∈ diffeoGroup o points :=
  mem_diffeoGroup_points o (mul_mem (inv_mem (sectionMap_mem o σ _)) hg) (correct_zero h)

/-- The mapping class of the corrected map. -/
def correctClass (σ : Bool) (g : ℂ ≃ₜ ℂ) (hg : g ∈ restGroup o) (h : g 0 ∈ domain σ) :
    Mod o points :=
  QuotientGroup.mk ⟨correct σ g, correct_mem o hg h⟩

/-- The class of a member that fixes `0`, corrected by either section, is its own class. -/
theorem correctClass_of_zero {σ : Bool} {g : ℂ ≃ₜ ℂ} (hg : g ∈ restGroup o) (h0 : g 0 = 0)
    (h : g 0 ∈ domain σ) :
    correctClass o σ g hg h = QuotientGroup.mk ⟨g, mem_diffeoGroup_points o hg h0⟩ := by
  refine congrArg QuotientGroup.mk (Subtype.ext ?_)
  show (sectionMap σ (g 0))⁻¹ * g = g
  rw [h0, sectionMap_self_zero, inv_one, one_mul]

/-- The transition class at a point of both domains: one section followed by the inverse of the
other. -/
def transition (σ σ' : Bool) (a : ℂ) (ha : a.re ^ 2 ≠ 1) : Mod o points :=
  correctClass o σ (sectionMap σ' a) (sectionMap_mem o σ' a)
    (by rw [sectionMap_zero_apply (Or.inr ha)]; exact Or.inr ha)

/-- Going over to the other section multiplies the class by the transition class. -/
theorem correctClass_eq_transition_mul {σ σ' : Bool} {g : ℂ ≃ₜ ℂ} (hg : g ∈ restGroup o)
    (h : g 0 ∈ domain σ) (h' : g 0 ∈ domain σ') (hre : (g 0).re ^ 2 ≠ 1) :
    correctClass o σ g hg h =
      transition o σ σ' (g 0) hre * correctClass o σ' g hg h' := by
  rw [transition, correctClass, correctClass, correctClass, ← QuotientGroup.mk_mul]
  refine congrArg QuotientGroup.mk (Subtype.ext ?_)
  show correct σ g = correct σ (sectionMap σ' (g 0)) * correct σ' g
  simp only [correct, sectionMap_zero_apply h']
  group

/-- Two members of the mapping class group of the three points joined by a family that is smooth
along a segment are in the same class. -/
theorem mk_eq_mk_of_family {K : ℝ → ℂ ≃ₜ ℂ} {a b : ℝ}
    (hK : ∀ t ∈ uIcc a b, K t ∈ diffeoGroup o points)
    (hs : ∀ t ∈ uIcc a b, ∀ w, ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => K p.1 p.2) (t, w)) :
    (QuotientGroup.mk ⟨K a, hK a left_mem_uIcc⟩ : Mod o points) =
      QuotientGroup.mk ⟨K b, hK b right_mem_uIcc⟩ := by
  let r : ℝ → ℝ := fun u => a + (b - a) * Real.smoothTransition u
  have hr : ∀ u, r u ∈ uIcc a b := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab]
      exact ⟨by simp only [r]; nlinarith, by simp only [r]; nlinarith⟩
    · rw [uIcc_of_ge hab]
      exact ⟨by simp only [r]; nlinarith, by simp only [r]; nlinarith⟩
  have hrd : ContDiff ℝ ∞ r :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  refine Mod.mk_eq_mk_iff.2 ⟨fun u => K (r u), fun u => hK _ (hr u), ?_, ?_, ?_⟩
  · exact contMDiff_prod_iff.2 (contDiff_iff_contDiffAt.2 fun q =>
      (hs (r q.1) (hr q.1) q.2).comp (f := fun p : ℝ × ℂ => (r p.1, p.2)) q
        (((hrd.comp contDiff_fst).prodMk contDiff_snd).contDiffAt))
  · simp [r, Real.smoothTransition.zero]
  · simp [r, Real.smoothTransition.one]

/-- The class corrected by one section is constant along a stretch of a smooth family on which
the track of `0` stays in the domain of that section. -/
theorem correctClass_eq_of_track {σ : Bool} {F : ℝ → ℂ ≃ₜ ℂ} (hF : ∀ t, F t ∈ restGroup o)
    (hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2) {a b : ℝ}
    (hd : ∀ t ∈ uIcc a b, F t 0 ∈ domain σ) :
    correctClass o σ (F a) (hF a) (hd a left_mem_uIcc) =
      correctClass o σ (F b) (hF b) (hd b right_mem_uIcc) :=
  mk_eq_mk_of_family o (K := fun t => correct σ (F t))
    (fun t ht => correct_mem o (hF t) (hd t ht)) fun t ht _ =>
      contDiffAt_sectionMap_symm (hs.comp (contDiff_fst.prodMk contDiff_const)).contDiffAt
        hs.contDiffAt (hd t ht)

/-- The transition class is constant on each of the three vertical strips. -/
theorem transition_eq_of_segment (σ σ' : Bool) {a b : ℂ} (ha : a.re ^ 2 ≠ 1) (hb : b.re ^ 2 ≠ 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (a + t • (b - a)).re ^ 2 ≠ 1) :
    transition o σ σ' a ha = transition o σ σ' b hb := by
  let z : ℝ → ℂ := fun t => a + t • (b - a)
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℂ => z p.1 := by fun_prop
  have hdom : ∀ τ, ∀ t ∈ uIcc (0 : ℝ) 1, z t ∈ domain τ := fun τ t ht =>
    Or.inr (h t (by rwa [uIcc_of_le zero_le_one] at ht))
  have h0 : ∀ t ∈ uIcc (0 : ℝ) 1, sectionMap σ' (z t) 0 = z t := fun t ht =>
    sectionMap_zero_apply (hdom σ' t ht)
  have hK := mk_eq_mk_of_family o (K := fun t => correct σ (sectionMap σ' (z t))) (a := 0) (b := 1)
    (fun t ht => correct_mem o (sectionMap_mem o σ' _) (by rw [h0 t ht]; exact hdom σ t ht))
    fun t ht w => contDiffAt_sectionMap_symm
      (contDiffAt_sectionMap hz.contDiffAt contDiffAt_const (hdom σ' t ht))
      (contDiffAt_sectionMap hz.contDiffAt contDiffAt_snd (hdom σ' t ht))
      (by rw [h0 t ht]; exact hdom σ t ht)
  simpa [transition, correctClass, z] using hK

/-- The transition from a domain to itself is trivial. -/
theorem transition_self (σ : Bool) (a : ℂ) (ha : a.re ^ 2 ≠ 1) : transition o σ σ a ha = 1 := by
  rw [transition, correctClass, QuotientGroup.eq_one_iff]
  convert one_mem (smoothIsotopicToOne o points)
  simp [correct, sectionMap_zero_apply (Or.inr ha : a ∈ domain σ)]

/-- The two transitions between two domains are inverse to each other. -/
theorem transition_swap (σ σ' : Bool) (a : ℂ) (ha : a.re ^ 2 ≠ 1) :
    transition o σ σ' a ha = (transition o σ' σ a ha)⁻¹ := by
  rw [transition, transition, correctClass, correctClass, ← QuotientGroup.mk_inv]
  refine congrArg QuotientGroup.mk (Subtype.ext ?_)
  show _ = (correct σ' (sectionMap σ a))⁻¹
  simp [correct, sectionMap_zero_apply (Or.inr ha : a ∈ domain σ),
    sectionMap_zero_apply (Or.inr ha : a ∈ domain σ')]

/-- In the middle strip the two sections have the same class. -/
theorem transition_middle (σ σ' : Bool) (a : ℂ) (ha : a.re ^ 2 ≠ 1) (h : |a.re| < 1) :
    transition o σ σ' a ha = 1 := by
  have h' : ∀ t ∈ Icc (0 : ℝ) 1, (a + t • ((0 : ℂ) - a)).re ^ 2 ≠ 1 := by
    rintro t ⟨ht0, ht1⟩ he
    have he' : ((1 - t) * a.re) ^ 2 = 1 := by
      rwa [show (a + t • ((0 : ℂ) - a)).re = (1 - t) * a.re by simp; ring] at he
    rcases sq_eq_one_iff.1 he' with h1 | h1 <;> nlinarith [abs_lt.1 h]
  rw [transition_eq_of_segment o σ σ' ha (by norm_num) h', transition, correctClass,
    QuotientGroup.eq_one_iff]
  convert one_mem (smoothIsotopicToOne o points)
  simp [correct, sectionMap_self_zero]

variable {o} {G : Subgroup (Mod o points)}
  (hl : transition o false true (-2) (by norm_num) ∈ G)
  (hr : transition o true false 2 (by norm_num) ∈ G)

include hl hr

/-- Every transition class lies in a subgroup that contains the two at `-2` and `2`. -/
theorem transition_mem (σ σ' : Bool) (a : ℂ) (ha : a.re ^ 2 ≠ 1) :
    transition o σ σ' a ha ∈ G := by
  by_cases hσ : σ = σ'
  · subst hσ; rw [transition_self]; exact one_mem _
  rcases lt_trichotomy |a.re| 1 with hlt | heq | hgt
  · rw [transition_middle o σ σ' a ha hlt]; exact one_mem _
  · exact absurd (by rw [← sq_abs, heq, one_pow]) ha
  · rcases lt_abs.1 hgt with hpos | hneg
    · rw [abs_of_pos (by linarith)] at hgt
      have e : ∀ s s', transition o s s' a ha = transition o s s' 2 (by norm_num) := fun s s' =>
        transition_eq_of_segment o s s' ha _ fun t ht he => by
          have he' : (a.re + t * (2 - a.re)) ^ 2 = 1 := by rw [← he]; simp
          rcases sq_eq_one_iff.1 he' with h1 | h1 <;> nlinarith [ht.1, ht.2,
            mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.2 ht.2)]
      cases σ <;> cases σ' <;> first | exact absurd rfl hσ | skip
      · rw [e, transition_swap]; exact inv_mem hr
      · rw [e]; exact hr
    · rw [abs_of_neg (by linarith)] at hgt
      have e : ∀ s s', transition o s s' a ha = transition o s s' (-2) (by norm_num) := fun s s' =>
        transition_eq_of_segment o s s' ha _ fun t ht he => by
          have he' : (a.re + t * (-2 - a.re)) ^ 2 = 1 := by rw [← he]; simp
          rcases sq_eq_one_iff.1 he' with h1 | h1 <;> nlinarith [ht.1, ht.2,
            mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.2 ht.2)]
      cases σ <;> cases σ' <;> first | exact absurd rfl hσ | skip
      · rw [e]; exact hl
      · rw [e, transition_swap]; exact inv_mem hl

/-- **Generation.**  A diffeomorphism of the plane that fixes `0` and ends a smooth family of
diffeomorphisms fixing `-1` and `1` which starts at the identity has its class, relative to the
three points, in every subgroup containing the transition classes at `-2` and `2`. -/
theorem mk_mem_of_family {F : ℝ → ℂ ≃ₜ ℂ} (hF : ∀ t, F t ∈ restGroup o)
    (hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2) (h0 : F 0 = 1) (h1 : F 1 0 = 0) :
    (QuotientGroup.mk ⟨F 1, mem_diffeoGroup_points o (hF 1) h1⟩ : Mod o points) ∈ G := by
  have hrest : ∀ t, F t 0 ∉ restPoints := fun t h => by
    have h2 : (0 : ℂ) = F t 0 := (F t).injective ((hF t).2 _ h).symm
    rw [← h2] at h
    exact notMem_restPoints (by norm_num) h
  have hzc : Continuous fun t => F t 0 :=
    (hs.comp (contDiff_id.prodMk contDiff_const)).continuous
  let Q : ℝ → Prop := fun t =>
    ∀ σ, ∀ h : F t 0 ∈ domain σ, correctClass o σ (F t) (hF t) h ∈ G
  have hQ : ∀ t σ, ∀ h : F t 0 ∈ domain σ, Q t ↔ correctClass o σ (F t) (hF t) h ∈ G := by
    refine fun t σ h => ⟨fun hq => hq σ h, fun hm σ' h' => ?_⟩
    by_cases hσ : σ' = σ
    · subst hσ; exact hm
    · have hre : (F t 0).re ^ 2 ≠ 1 := by
        rcases h with h | h
        · rcases h' with h' | h'
          · cases σ <;> cases σ' <;> simp [sign] at h h' hσ <;> linarith
          · exact h'
        · exact h
      rw [correctClass_eq_transition_mul o (hF t) h' h hre]
      exact mul_mem (transition_mem hl hr σ' σ _ hre) hm
  have hloc : IsLocallyConstant Q := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨σ, hσ⟩ := exists_mem_domain (hrest t)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((isOpen_domain σ).preimage hzc) t hσ
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs''
    have hsub : ∀ u ∈ uIcc s t, F u 0 ∈ domain σ := fun u hu => hball <| by
      rw [Real.ball_eq_Ioo] at hs'' ⊢
      exact ⟨lt_of_lt_of_le (lt_min hs''.1 (by linarith)) hu.1,
        lt_of_le_of_lt hu.2 (max_lt hs''.2 (by linarith))⟩
    refine propext ?_
    rw [hQ s σ (hball hs''), hQ t σ hσ, correctClass_eq_of_track o hF hs hsub]
  have h00 : F 0 0 = 0 := by rw [h0]; rfl
  have hd0 : F 0 0 ∈ domain true := by rw [h00]; exact Or.inr (by norm_num)
  have hd1 : F 1 0 ∈ domain true := by rw [h1]; exact Or.inr (by norm_num)
  have hQ0 : Q 0 := by
    refine (hQ 0 true hd0).2 ?_
    rw [correctClass_of_zero o (hF 0) h00]
    convert one_mem G
    rw [QuotientGroup.eq_one_iff]
    convert one_mem (smoothIsotopicToOne o points)
    exact h0
  have hQ1 : Q 1 := by rw [hloc.apply_eq_of_preconnectedSpace 1 0]; exact hQ0
  simpa [correctClass_of_zero o (hF 1) h1] using hQ1 true hd1

end Surface.ThreePointPlane

end
