import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Section
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Pure mapping classes of the four-punctured sphere are twist words

A diffeomorphism of the plane that is joined to the identity by an isotopy fixing `±1`, and that
fixes `0`, has relative to the three points the mapping class of a word in two transition classes.
Along the isotopy the track of `0` changes between the two parts of the twice punctured plane, and
each change multiplies the class by the transition class of a strip.

## Main results

* `Canon.FourPuncturedSphere.mk_mem_range_twistHom`: the generation theorem.
-/

noncomputable section

open Set Complex
open scoped Manifold ContDiff

namespace Canon.FourPuncturedSphere

variable (o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ)

/-- A diffeomorphism isotopic to the identity with the points at rest fixed, and fixing `0`, as a
marked diffeomorphism. -/
def toMarked (g : ℂ ≃ₜ ℂ) (h : IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints g) (h0 : g 0 = 0) :
    markedDiffeomorphismGroup o (points : Set ℂ) :=
  ⟨g, by
    have hfix : ∀ p ∈ (points : Set ℂ), g p = p := fun p hp => by
      obtain ⟨F, G, -, -, -, -, hP, -, h1⟩ := h
      simp only [points, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · rw [← h1, hP 1 _ (Or.inl rfl)]
      · exact h0
      · rw [← h1, hP 1 _ (Or.inr rfl)]
    refine ⟨?_, h.isOrientationPreserving o, ?_⟩
    · obtain ⟨F, G, hF, hG, hGF, hFG, -, -, h1⟩ := h
      have hs : ∀ x, g.symm x = G (1, x) := fun x => g.injective <| by
        rw [Homeomorph.apply_symm_apply, ← h1, hFG]
      have hpair : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ fun x : ℂ => ((1 : ℝ), x) :=
        contMDiff_const.prodMk contMDiff_id
      refine ⟨?_, ?_⟩
      · rw [show (g : ℂ → ℂ) = fun x => F (1, x) from funext fun x => (h1 x).symm]
        exact hF.comp hpair
      · rw [show (g.symm : ℂ → ℂ) = fun x => G (1, x) from funext hs]
        exact hG.comp hpair
    · exact (image_congr hfix).trans (image_id' _)⟩

/-- The underlying map of a marked diffeomorphism built from a map. -/
@[simp] theorem coe_toMarked (g : ℂ ≃ₜ ℂ) (h : IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints g)
    (h0 : g 0 = 0) : (toMarked o g h h0 : ℂ ≃ₜ ℂ) = g := rfl

/-- The homeomorphism moved back to fix `0` by the section of sign `σ` at the image of `0`. -/
def correct (σ : Bool) (g : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ := (sectionMap σ (g 0))⁻¹ * g

/-- The corrected map fixes `0`. -/
theorem correct_zero {σ : Bool} {g : ℂ ≃ₜ ℂ} (h : g 0 ∈ domain σ) : correct σ g 0 = 0 := by
  show (sectionMap σ (g 0)).symm (g 0) = 0
  rw [Homeomorph.symm_apply_eq, sectionMap_zero_apply h]

/-- The corrected map is still isotopic to the identity with the points at rest fixed. -/
theorem correct_mem (σ : Bool) {g : ℂ ≃ₜ ℂ}
    (hg : IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints g) :
    IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (correct σ g) :=
  (sectionMap_mem σ _).symm.comp hg

/-- The mapping class of a diffeomorphism moved back to fix `0` by the section of sign `σ`. -/
def correctClass (σ : Bool) (g : ℂ ≃ₜ ℂ) (hg : IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints g)
    (h : g 0 ∈ domain σ) : MappingClassGroup o (points : Set ℂ) :=
  MappingClassGroup.mk o _ (toMarked o (correct σ g) (correct_mem σ hg) (correct_zero h))

/-- The transition class at a point of both parts: one section followed by the inverse of the
other. -/
def transition (σ σ' : Bool) (a : ℂ) (ha : a.re ^ 2 ≠ 1) :
    MappingClassGroup o (points : Set ℂ) :=
  correctClass o σ (sectionMap σ' a) (sectionMap_mem σ' a)
    (by rw [sectionMap_zero_apply (Or.inr ha)]; exact Or.inr ha)

/-- Going over to the other part multiplies the class by the transition class. -/
theorem correctClass_eq_transition_mul {σ σ' : Bool} {g : ℂ ≃ₜ ℂ}
    (hg : IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints g) (h : g 0 ∈ domain σ)
    (h' : g 0 ∈ domain σ') (hre : (g 0).re ^ 2 ≠ 1) :
    correctClass o σ g hg h =
      transition o σ σ' (g 0) hre * correctClass o σ' g hg h' := by
  rw [transition, correctClass, correctClass, correctClass, ← map_mul]
  refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
  simp [correct, sectionMap_zero_apply h']

/-- A family of marked diffeomorphisms of the plane that all fix `0` and the points at rest. -/
theorem mk_toMarked_eq {K : ℝ → ℂ ≃ₜ ℂ}
    {hK : ∀ t, IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (K t)} {a b : ℝ}
    (h0 : ∀ t ∈ uIcc a b, K t 0 = 0)
    (hs : ∀ t ∈ uIcc a b, ∀ w, ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => K p.1 p.2) (t, w))
    (hs' : ∀ t ∈ uIcc a b, ∀ w, ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => (K p.1).symm p.2) (t, w)) :
    MappingClassGroup.mk o _ (toMarked o (K a) (hK a) (h0 a left_mem_uIcc)) =
      MappingClassGroup.mk o _ (toMarked o (K b) (hK b) (h0 b right_mem_uIcc)) := by
  classical
  let L : ℝ → markedDiffeomorphismGroup o (points : Set ℂ) := fun t =>
    if ht : t ∈ uIcc a b then toMarked o (K t) (hK t) (h0 t ht) else 1
  have hL : ∀ t ∈ uIcc a b, (L t : ℂ ≃ₜ ℂ) = K t := fun t ht => by simp [L, ht]
  have := MappingClassGroup.mk_eq_mk_of_family L (a := a) (b := b) ?_ ?_ ?_
  · convert this using 2 <;> refine Subtype.ext ?_
    · rw [coe_toMarked, hL a left_mem_uIcc]
    · rw [coe_toMarked, hL b right_mem_uIcc]
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn]
    refine ContDiffOn.congr (fun p hp => (hs p.1 hp.1 p.2).contDiffWithinAt) fun p hp => ?_
    rw [hL p.1 hp.1]
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn]
    refine ContDiffOn.congr (fun p hp => (hs' p.1 hp.1 p.2).contDiffWithinAt) fun p hp => ?_
    rw [hL p.1 hp.1]
  · intro t ht p hp
    rw [hL t ht, hL a left_mem_uIcc]
    simp only [points, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · obtain ⟨F, G, -, -, -, -, hP, -, h1⟩ := hK t
      obtain ⟨F', G', -, -, -, -, hP', -, h1'⟩ := hK a
      rw [← h1, ← h1', hP 1 _ (Or.inl rfl), hP' 1 _ (Or.inl rfl)]
    · rw [h0 t ht, h0 a left_mem_uIcc]
    · obtain ⟨F, G, -, -, -, -, hP, -, h1⟩ := hK t
      obtain ⟨F', G', -, -, -, -, hP', -, h1'⟩ := hK a
      rw [← h1, ← h1', hP 1 _ (Or.inr rfl), hP' 1 _ (Or.inr rfl)]

/-- The class corrected by one section is constant along a stretch of a smooth family on which
the track of `0` stays in the part of that section. -/
theorem correctClass_eq_of_track {σ : Bool} {F : ℝ → ℂ ≃ₜ ℂ}
    (hF : ∀ t, IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (F t))
    (hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2)
    (hs' : ContDiff ℝ ∞ fun p : ℝ × ℂ => (F p.1).symm p.2) {a b : ℝ}
    (hd : ∀ t ∈ uIcc a b, F t 0 ∈ domain σ) :
    correctClass o σ (F a) (hF a) (hd a left_mem_uIcc) =
      correctClass o σ (F b) (hF b) (hd b right_mem_uIcc) := by
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 0 :=
    hs.comp (contDiff_fst.prodMk contDiff_const)
  refine mk_toMarked_eq o (K := fun t => correct σ (F t)) (hK := fun t => correct_mem σ (hF t))
    (fun t ht => correct_zero (hd t ht)) (fun t ht w => ?_) fun t ht w => ?_
  · exact contDiffAt_sectionMap_symm hz.contDiffAt hs.contDiffAt (hd t ht)
  · exact hs'.contDiffAt.comp (t, w) (contDiffAt_fst.prodMk
      (contDiffAt_sectionMap hz.contDiffAt contDiffAt_snd (hd t ht)))

/-- The transition class is constant on each of the three vertical strips. -/
theorem transition_eq_of_segment (σ σ' : Bool) {a b : ℂ} (ha : a.re ^ 2 ≠ 1) (hb : b.re ^ 2 ≠ 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (a + t • (b - a)).re ^ 2 ≠ 1) :
    transition o σ σ' a ha = transition o σ σ' b hb := by
  let z : ℝ → ℂ := fun t => a + t • (b - a)
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℂ => z p.1 := by fun_prop
  have h0 : ∀ t ∈ uIcc (0 : ℝ) 1, sectionMap σ' (z t) 0 = z t := fun t ht =>
    sectionMap_zero_apply (Or.inr (h t (by rwa [uIcc_of_le zero_le_one] at ht)))
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, sectionMap σ' (z t) 0 ∈ domain σ := fun t ht => by
    rw [h0 t ht]
    exact Or.inr (h t (by rwa [uIcc_of_le zero_le_one] at ht))
  have hK := mk_toMarked_eq o (K := fun t => correct σ (sectionMap σ' (z t)))
    (hK := fun t => correct_mem σ (sectionMap_mem σ' (z t))) (a := 0) (b := 1)
    (fun t ht => correct_zero (hd t ht)) (fun t ht w => ?_) fun t ht w => ?_
  · simpa [transition, correctClass, z] using hK
  · have hdom : z t ∈ domain σ' := Or.inr (h t (by rwa [uIcc_of_le zero_le_one] at ht))
    exact contDiffAt_sectionMap_symm
      (contDiffAt_sectionMap hz.contDiffAt contDiffAt_const hdom)
      (contDiffAt_sectionMap hz.contDiffAt contDiffAt_snd hdom) (hd t ht)
  · have hdom : z t ∈ domain σ' := Or.inr (h t (by rwa [uIcc_of_le zero_le_one] at ht))
    exact contDiffAt_sectionMap_symm hz.contDiffAt (contDiffAt_sectionMap
      (contDiffAt_sectionMap hz.contDiffAt contDiffAt_const hdom) contDiffAt_snd (hd t ht)) hdom

/-- The twist about the left pair of points. -/
def leftTwist : MappingClassGroup o (points : Set ℂ) :=
  transition o false true (-2) (by norm_num)

/-- The twist about the right pair of points. -/
def rightTwist : MappingClassGroup o (points : Set ℂ) :=
  transition o true false 2 (by norm_num)

/-- A word in the two twists, `false` standing for the left one. -/
def twistHom : FreeGroup Bool →* MappingClassGroup o (points : Set ℂ) :=
  FreeGroup.lift fun b => bif b then rightTwist o else leftTwist o

/-- The transition from a part to itself is trivial. -/
theorem transition_self (σ : Bool) (a : ℂ) (ha : a.re ^ 2 ≠ 1) : transition o σ σ a ha = 1 := by
  rw [transition, correctClass, ← map_one (MappingClassGroup.mk o (points : Set ℂ))]
  refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
  simp [correct, sectionMap_zero_apply (Or.inr ha : a ∈ domain σ)]

/-- The two transitions between two parts are inverse to each other. -/
theorem transition_swap (σ σ' : Bool) (a : ℂ) (ha : a.re ^ 2 ≠ 1) :
    transition o σ σ' a ha = (transition o σ' σ a ha)⁻¹ := by
  rw [transition, transition, correctClass, correctClass, ← map_inv]
  refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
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
    ← map_one (MappingClassGroup.mk o (points : Set ℂ))]
  refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
  simp [correct, sectionMap_self_zero]

/-- Every transition class is a twist word. -/
theorem transition_mem_range (σ σ' : Bool) (a : ℂ) (ha : a.re ^ 2 ≠ 1) :
    transition o σ σ' a ha ∈ (twistHom o).range := by
  by_cases hσ : σ = σ'
  · subst hσ; rw [transition_self]; exact one_mem _
  rcases lt_trichotomy |a.re| 1 with hlt | heq | hgt
  · rw [transition_middle o σ σ' a ha hlt]; exact one_mem _
  · exact absurd (by rw [← sq_abs, heq, one_pow]) ha
  · rcases lt_abs.1 hgt with hr | hl
    · rw [abs_of_pos (by linarith)] at hgt
      have e : ∀ s s', transition o s s' a ha = transition o s s' 2 (by norm_num) := fun s s' =>
        transition_eq_of_segment o s s' ha _ fun t ht he => by
          have he' : (a.re + t * (2 - a.re)) ^ 2 = 1 := by rw [← he]; simp
          rcases sq_eq_one_iff.1 he' with h1 | h1 <;> nlinarith [ht.1, ht.2,
            mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.2 ht.2)]
      have hm : rightTwist o ∈ (twistHom o).range := ⟨FreeGroup.of true, by simp [twistHom]⟩
      cases σ <;> cases σ' <;> first | exact absurd rfl hσ | skip
      · rw [e, transition_swap]; exact inv_mem hm
      · rw [e]; exact hm
    · rw [abs_of_neg (by linarith)] at hgt
      have e : ∀ s s', transition o s s' a ha = transition o s s' (-2) (by norm_num) := fun s s' =>
        transition_eq_of_segment o s s' ha _ fun t ht he => by
          have he' : (a.re + t * (-2 - a.re)) ^ 2 = 1 := by rw [← he]; simp
          rcases sq_eq_one_iff.1 he' with h1 | h1 <;> nlinarith [ht.1, ht.2,
            mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.2 ht.2)]
      have hm : leftTwist o ∈ (twistHom o).range := ⟨FreeGroup.of false, by simp [twistHom]⟩
      cases σ <;> cases σ' <;> first | exact absurd rfl hσ | skip
      · rw [e]; exact hm
      · rw [e, transition_swap]; exact inv_mem hm

/-- **Generation.** A diffeomorphism of the plane isotopic to the identity with `±1` fixed, which
fixes `0`, has relative to the three points the class of a twist word. -/
theorem mk_mem_range_twistHom (f : markedDiffeomorphismGroup o (points : Set ℂ))
    (hf : IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (f : ℂ ≃ₜ ℂ))
    (h0 : (f : ℂ ≃ₜ ℂ) 0 = 0) :
    MappingClassGroup.mk o _ f ∈ (twistHom o).range := by
  obtain ⟨F, G, hF, hG, hGF, hFG, hP, hF0, hF1⟩ := hf
  let Φ : ℝ → ℂ ≃ₜ ℂ := fun t =>
    { toFun := fun x => F (t, x)
      invFun := fun x => G (t, x)
      left_inv := hGF t
      right_inv := hFG t
      continuous_toFun := hF.continuous.comp (Continuous.prodMk_right t)
      continuous_invFun := hG.continuous.comp (Continuous.prodMk_right t) }
  have hscale : ∀ t : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      fun p : ℝ × ℂ => (p.1 * t, p.2) := fun t =>
    ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hΦ : ∀ t, IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (Φ t) := fun t =>
    ⟨fun p => F (p.1 * t, p.2), fun p => G (p.1 * t, p.2),
      hF.comp (hscale t), hG.comp (hscale t), fun s x => hGF _ x, fun s x => hFG _ x,
      fun s p hp => hP _ p hp, fun x => by simp [hF0], fun x => by simp [Φ]⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => Φ p.1 p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hF
    exact hF
  have hs' : ContDiff ℝ ∞ fun p : ℝ × ℂ => (Φ p.1).symm p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hG
    exact hG
  have hrest : ∀ t, Φ t 0 ∉ restPoints := fun t h => by
    have h2 : (0 : ℂ) = Φ t 0 := (Φ t).injective (hP t _ h).symm
    rw [← h2] at h
    exact notMem_restPoints (by norm_num) h
  have hzc : Continuous fun t => Φ t 0 := hF.continuous.comp (Continuous.prodMk_left 0)
  let Q : ℝ → Prop := fun t =>
    ∀ σ, ∀ h : Φ t 0 ∈ domain σ, correctClass o σ (Φ t) (hΦ t) h ∈ (twistHom o).range
  have hQ : ∀ t σ, ∀ h : Φ t 0 ∈ domain σ,
      Q t ↔ correctClass o σ (Φ t) (hΦ t) h ∈ (twistHom o).range := fun t σ h => by
    refine ⟨fun hq => hq σ h, fun hm σ' h' => ?_⟩
    by_cases hσ : σ' = σ
    · subst hσ; exact hm
    · have hre : (Φ t 0).re ^ 2 ≠ 1 := by
        rcases h with h | h
        · rcases h' with h' | h'
          · cases σ <;> cases σ' <;> simp [sign] at h h' hσ <;> linarith
          · exact h'
        · exact h
      rw [correctClass_eq_transition_mul o (hΦ t) h' h hre]
      exact mul_mem (transition_mem_range o σ' σ _ hre) hm
  have hloc : IsLocallyConstant Q := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨σ, hσ⟩ := exists_mem_domain (hrest t)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((isOpen_domain σ).preimage hzc) t hσ
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs''
    have hsub : ∀ u ∈ uIcc s t, Φ u 0 ∈ domain σ := fun u hu => hball <| by
      rw [Real.ball_eq_Ioo] at hs'' ⊢
      exact ⟨lt_of_lt_of_le (lt_min hs''.1 (by linarith)) hu.1,
        lt_of_le_of_lt hu.2 (max_lt hs''.2 (by linarith))⟩
    refine propext ?_
    rw [hQ s σ (hball hs''), hQ t σ hσ, correctClass_eq_of_track o hΦ hs hs' hsub]
  have h00 : Φ 0 0 = 0 := hF0 0
  have hd0 : Φ 0 0 ∈ domain true := by rw [h00]; exact Or.inr (by norm_num)
  have hd1 : Φ 1 0 ∈ domain true := by
    rw [show Φ 1 0 = (f : ℂ ≃ₜ ℂ) 0 from hF1 0, h0]; exact Or.inr (by norm_num)
  have hQ0 : Q 0 := by
    refine (hQ 0 true hd0).2 ?_
    convert one_mem (twistHom o).range
    rw [correctClass, ← map_one (MappingClassGroup.mk o (points : Set ℂ))]
    refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
    simp [correct, sectionMap_self_zero, Φ, hF0]
  have hQ1 : Q 1 := by rw [hloc.apply_eq_of_preconnectedSpace 1 0]; exact hQ0
  convert hQ1 true hd1 using 1
  rw [correctClass]
  refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
  simp [correct, Φ, hF1, h0, sectionMap_self_zero]

end Canon.FourPuncturedSphere

end
