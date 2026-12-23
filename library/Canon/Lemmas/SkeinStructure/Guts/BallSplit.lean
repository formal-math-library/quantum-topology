/-
A ball split along a slab over a band of its sphere, and two balls joined along a disc.
-/
import Canon.Lemmas.SkeinStructure.Guts.BallCharts

/-!
# Splitting and joining balls

A band in the sphere of a ball is the rim of an open slab in the ball whose two sides are balls.
Two balls that meet in a disc of both spheres make a ball.

## Main definitions

* `SkeinStructure.Guts.squeeze`: the line squeezed onto an interval, fixing `[-1, 1]`.

## Main results

* `SkeinStructure.Guts.exists_slab`.
* `SkeinStructure.Guts.nonempty_homeomorph_union`.
-/

open Set Metric Topology BallCut

noncomputable section

namespace SkeinStructure.Guts

/-- The line squeezed onto `(-c, c)`, fixing `[-1, 1]`. -/
def squeeze (c t : ℝ) : ℝ :=
  t / max |t| 1 * (c - (c - 1) / max |t| 1)

/-- The squeeze fixes the middle interval. -/
theorem squeeze_of_abs_le {c t : ℝ} (ht : |t| ≤ 1) : squeeze c t = t := by
  simp [squeeze, max_eq_right ht]

/-- The squeeze lies in the interval. -/
theorem abs_squeeze_lt {c : ℝ} (hc : 1 < c) (t : ℝ) : |squeeze c t| < c := by
  rcases le_or_gt |t| 1 with h | h
  · rw [squeeze_of_abs_le h]
    linarith
  · have h' : 0 < |t| := by linarith
    rw [squeeze, max_eq_left h.le, abs_mul, abs_div, abs_abs, div_self h'.ne', one_mul]
    have h1 : (c - 1) / |t| < c - 1 := div_lt_self (by linarith) h
    have h2 : 0 < (c - 1) / |t| := div_pos (by linarith) h'
    rw [abs_of_pos (by linarith)]
    linarith

/-- The squeeze is increasing. -/
theorem strictMono_squeeze {c : ℝ} (hc : 1 < c) : StrictMono (squeeze c) := by
  have key : ∀ t : ℝ, 1 ≤ t → squeeze c t = c - (c - 1) / t := fun t ht => by
    have h : |t| = t := abs_of_pos (by linarith)
    rw [squeeze, h, max_eq_left ht, div_self (by linarith), one_mul]
  have key' : ∀ t : ℝ, t ≤ -1 → squeeze c t = -(c - (c - 1) / -t) := fun t ht => by
    have h : |t| = -t := abs_of_neg (by linarith)
    rw [squeeze, h, max_eq_left (by linarith), div_neg, div_self (by linarith)]
    ring
  have m1 : StrictMonoOn (squeeze c) (Ici 1) := fun a ha b hb hab => by
    rw [key a ha, key b hb]
    have := div_lt_div_of_pos_left (show 0 < c - 1 by linarith)
      (show (0 : ℝ) < a by linarith [mem_Ici.1 ha]) hab
    linarith
  have m2 : StrictMonoOn (squeeze c) (Icc (-1) 1) := fun a ha b hb hab => by
    rwa [squeeze_of_abs_le (abs_le.2 ha), squeeze_of_abs_le (abs_le.2 hb)]
  have m3 : StrictMonoOn (squeeze c) (Iic (-1)) := fun a ha b hb hab => by
    rw [key' a ha, key' b hb]
    have := div_lt_div_of_pos_left (show 0 < c - 1 by linarith)
      (show (0 : ℝ) < -b by linarith [mem_Iic.1 hb]) (show -b < -a by linarith)
    linarith
  have h12 := m3.union m2 isGreatest_Iic (isLeast_Icc (by norm_num))
  rw [Iic_union_Icc_eq_Iic (by norm_num)] at h12
  have h := h12.union m1 isGreatest_Iic isLeast_Ici
  rwa [Iic_union_Ici, strictMonoOn_univ] at h

/-- Every point of the interval is a value of the squeeze. -/
theorem range_squeeze {c : ℝ} (hc : 1 < c) : range (squeeze c) = Ioo (-c) c := by
  refine Subset.antisymm ?_ fun s hs => ?_
  · rintro _ ⟨t, rfl⟩
    exact abs_lt.1 (abs_squeeze_lt hc t)
  rcases le_or_gt |s| 1 with h | h
  · exact ⟨s, squeeze_of_abs_le h⟩
  have hlt : |s| < c := abs_lt.2 hs
  have hd : 0 < c - |s| := by linarith
  have hr : 1 ≤ (c - 1) / (c - |s|) := by rw [le_div_iff₀ hd]; linarith
  refine ⟨s / |s| * ((c - 1) / (c - |s|)), ?_⟩
  have habs : |s / |s| * ((c - 1) / (c - |s|))| = (c - 1) / (c - |s|) := by
    rw [abs_mul, abs_div, abs_abs, div_self (by linarith), one_mul, abs_of_pos (by linarith)]
  rw [squeeze, habs, max_eq_left hr]
  have hs0 : |s| ≠ 0 := by linarith
  have hd0 : c - |s| ≠ 0 := hd.ne'
  have hc0 : c - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The squeeze is an open embedding. -/
theorem isOpenEmbedding_squeeze {c : ℝ} (hc : 1 < c) : IsOpenEmbedding (squeeze c) := by
  refine ⟨(strictMono_squeeze hc).isEmbedding_of_ordConnected ?_, ?_⟩ <;> rw [range_squeeze hc]
  exacts [ordConnected_Ioo, isOpen_Ioo]

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A band in the sphere of a ball bounds an open slab in it, whose two sides are balls. -/
theorem exists_slab {B T : Set X} (hB : IsBallPair (ℂ × ℝ) B T) {β : ℂ × ℝ → X}
    (hβ : ContinuousOn β (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)))
    (hβi : InjOn β (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)))
    (hβm : MapsTo β (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) (B ∩ T)) :
    ∃ (s : C(closedBall (0 : ℂ) 1 × ℝ, X)) (A₁ A₂ : Set X), IsEmbedding s ∧ range s ⊆ B ∧
      IsClosed (B \ range s) ∧ (∀ p, s p ∈ T ↔ ‖(p.1 : ℂ)‖ = 1) ∧
      (∀ p, ‖(p.1 : ℂ)‖ = 1 → s p = β (p.1, squeeze 2 p.2 / 4)) ∧
      closure (range s) ∩ T ⊆ β '' (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) ∧
      B \ s '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = A₁ ∪ A₂ ∧ Disjoint A₁ A₂ ∧
      IsBallPair (ℂ × ℝ) A₁ (T ∪ s '' {p | p.2 = 1}) ∧
      IsBallPair (ℂ × ℝ) A₂ (T ∪ s '' {p | p.2 = -1}) ∧
      s '' {p | p.2 = 1} ⊆ A₁ ∧ s '' {p | p.2 = -1} ⊆ A₂ := by
  obtain ⟨c, hcT, hcβ⟩ := exists_ballChart_of_band hB hβ hβi hβm
  let C : closedBall (0 : ℂ × ℝ) 1 → X := fun p => c p
  have hC : IsEmbedding C := IsEmbedding.subtypeVal.comp c.isEmbedding
  have hCr : range C = B := by
    rw [show C = Subtype.val ∘ c from rfl, range_comp, c.range_coe, image_univ, Subtype.range_coe]
  have hcpt : ∀ S : Set (closedBall (0 : ℂ × ℝ) 1), IsClosed S → IsClosed (C '' S) :=
    fun S hS => (hS.isCompact.image hC.continuous).isClosed
  have hc2 : Continuous fun p : closedBall (0 : ℂ × ℝ) 1 => (p : ℂ × ℝ).2 := by fun_prop
  have hCT : ∀ p, C p ∈ T ↔ max ‖(p : ℂ × ℝ).1‖ |(p : ℂ × ℝ).2| = 1 := fun p => by
    rw [hcT p, Prod.norm_def, Real.norm_eq_abs]
  have hsq : ∀ t, |squeeze 2 t / 4| < 1 / 2 := fun t => by
    have := abs_squeeze_lt (show (1 : ℝ) < 2 by norm_num) t
    rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]
    linarith
  let q : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : ℂ × ℝ) 1 := fun p =>
    ⟨(p.1, squeeze 2 p.2 / 4), by
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
      exact max_le (mem_closedBall_zero_iff.1 p.1.2) ((hsq p.2).le.trans (by norm_num))⟩
  have hq : IsEmbedding q :=
    (IsEmbedding.subtypeVal.prodMap (((Homeomorph.mulRight₀ (4⁻¹ : ℝ) (by norm_num)).isEmbedding
      ).comp (isOpenEmbedding_squeeze one_lt_two).isEmbedding)).codRestrict _ fun p => (q p).2
  have hz : ∀ p : closedBall (0 : ℂ × ℝ) 1, ‖(p : ℂ × ℝ).1‖ ≤ 1 := fun p =>
    (norm_fst_le (p : ℂ × ℝ)).trans (mem_closedBall_zero_iff.1 p.2)
  have hqr : range q = {p : closedBall (0 : ℂ × ℝ) 1 | |(p : ℂ × ℝ).2| < 1 / 2} := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨p, rfl⟩
      exact hsq p.2
    · obtain ⟨t, ht⟩ : 4 * (p : ℂ × ℝ).2 ∈ range (squeeze 2) := by
        rw [range_squeeze one_lt_two]
        exact ⟨by linarith [(abs_lt.1 (mem_ofPred.1 hp)).1],
          by linarith [(abs_lt.1 (mem_ofPred.1 hp)).2]⟩
      exact ⟨(⟨_, mem_closedBall_zero_iff.2 (hz p)⟩, t), Subtype.ext (Prod.ext rfl (by
        simp only [q, ht]; ring))⟩
  -- the pieces between two levels
  have box : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → ∀ T' : Set X,
      (∀ p : closedBall (0 : ℂ × ℝ) 1, (p : ℂ × ℝ).2 ∈ Icc a b →
        (C p ∈ T' ↔ ‖(p : ℂ × ℝ).1‖ = 1 ∨ (p : ℂ × ℝ).2 = a ∨ (p : ℂ × ℝ).2 = b)) →
      IsBallPair (ℂ × ℝ) (C '' {p : closedBall (0 : ℂ × ℝ) 1 | (p : ℂ × ℝ).2 ∈ Icc a b}) T' := by
    intro a b ha hab hb T' hT'
    have hd : 0 < b - a := by linarith
    have hh : ∀ p : closedBall (0 : ℂ × ℝ) 1, (p : ℂ × ℝ).2 ∈ Icc a b →
        |(2 * (p : ℂ × ℝ).2 - a - b) / (b - a)| ≤ 1 := fun p hp => by
      rw [abs_le, le_div_iff₀ hd, div_le_iff₀ hd]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    let S : Set (closedBall (0 : ℂ × ℝ) 1) := {p | (p : ℂ × ℝ).2 ∈ Icc a b}
    let f : S → closedBall (0 : ℂ × ℝ) 1 := fun p =>
      ⟨((p : ℂ × ℝ).1, (2 * (p : ℂ × ℝ).2 - a - b) / (b - a)), by
        rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
        exact max_le (hz p.1) (hh p.1 p.2)⟩
    have hf : Continuous f := by fun_prop
    have hfb : Function.Bijective f := by
      refine ⟨fun p r h => ?_, fun y => ?_⟩
      · simp only [f, Subtype.mk.injEq, Prod.mk.injEq] at h
        refine Subtype.ext (Subtype.ext (Prod.ext h.1 ?_))
        have := h.2
        field_simp at this
        linarith
      · have hy := mem_closedBall_zero_iff.1 y.2
        rw [Prod.norm_def, Real.norm_eq_abs] at hy
        have hy2 := abs_le.1 ((le_max_right _ _).trans hy)
        have hm : ((b - a) * (y : ℂ × ℝ).2 + a + b) / 2 ∈ Icc a b := ⟨by nlinarith, by nlinarith⟩
        refine ⟨⟨⟨((y : ℂ × ℝ).1, ((b - a) * (y : ℂ × ℝ).2 + a + b) / 2), ?_⟩, hm⟩,
          Subtype.ext (Prod.ext rfl ?_)⟩
        · rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
          exact max_le ((le_max_left _ _).trans hy)
            (abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩)
        · simp only [f]
          field_simp
          ring
    have : CompactSpace S := isCompact_iff_compactSpace.1
      ((isClosed_Icc.preimage hc2).isCompact)
    let F : S ≃ₜ closedBall (0 : ℂ × ℝ) 1 :=
      hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
    refine ⟨(hC.homeomorphImage S).symm.trans F, fun x => ?_⟩
    obtain ⟨p, rfl⟩ := (hC.homeomorphImage S).surjective x
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    change C p.1 ∈ T' ↔ ‖(f p : ℂ × ℝ)‖ = 1
    rw [hT' p.1 p.2, Prod.norm_def, Real.norm_eq_abs]
    have h2 := hh p.1 p.2
    have h1 := hz p.1
    simp only [f]
    constructor
    · rintro (h | h | h)
      · rw [h]; exact max_eq_left h2
      all_goals
        rw [h, show |_ / (b - a)| = 1 from ?_]
        · exact max_eq_right h1
      · rw [show 2 * a - a - b = -(b - a) by ring, neg_div, abs_neg, div_self hd.ne', abs_one]
      · rw [show 2 * b - a - b = b - a by ring, div_self hd.ne', abs_one]
    · intro h
      rcases max_choice ‖(p.1 : ℂ × ℝ).1‖
        |(2 * (p.1 : ℂ × ℝ).2 - a - b) / (b - a)| with e | e
      · exact Or.inl (e.symm.trans h)
      · rcases eq_or_eq_neg_of_abs_eq (e.symm.trans h) with h' | h' <;> field_simp at h'
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inr (Or.inl (by linarith))
  have hlevel : ∀ t : ℝ, |t| ≤ 1 →
      C '' {p : closedBall (0 : ℂ × ℝ) 1 | (p : ℂ × ℝ).2 = t / 4} = C ∘ q '' {p | p.2 = t} := by
    intro t ht
    rw [image_comp]
    congr 1
    refine Subset.antisymm (fun p hp => ?_) ?_
    · refine ⟨(⟨_, mem_closedBall_zero_iff.2 (hz p)⟩, t), rfl, Subtype.ext (Prod.ext rfl ?_)⟩
      simp only [q, squeeze_of_abs_le ht]
      exact hp.symm
    · rintro _ ⟨p, hp, rfl⟩
      show squeeze 2 p.2 / 4 = t / 4
      rw [show p.2 = t from hp, squeeze_of_abs_le ht]
  have hopen : C ∘ q '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = 
      C '' {p : closedBall (0 : ℂ × ℝ) 1 | |(p : ℂ × ℝ).2| < 1 / 4} := by
    rw [image_comp]
    congr 1
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨p, hp, rfl⟩
      show |squeeze 2 p.2 / 4| < 1 / 4
      rw [squeeze_of_abs_le (abs_le.2 ⟨hp.1.le, hp.2.le⟩), abs_lt]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · have hp' : |4 * (p : ℂ × ℝ).2| < 1 := by
        rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
        linarith [mem_ofPred.1 hp]
      refine ⟨(⟨_, mem_closedBall_zero_iff.2 (hz p)⟩, 4 * (p : ℂ × ℝ).2), abs_lt.1 hp',
        Subtype.ext (Prod.ext rfl ?_)⟩
      simp only [q, squeeze_of_abs_le hp'.le]
      ring
  refine ⟨⟨C ∘ q, hC.continuous.comp hq.continuous⟩,
    C '' {p : closedBall (0 : ℂ × ℝ) 1 | (p : ℂ × ℝ).2 ∈ Icc (1 / 4) 1},
    C '' {p : closedBall (0 : ℂ × ℝ) 1 | (p : ℂ × ℝ).2 ∈ Icc (-1) (-1 / 4)}, hC.comp hq, ?_, ?_,
    fun p => ?_, fun p hp => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [ContinuousMap.coe_mk]
  · rw [← hCr]
    exact range_comp_subset_range q C
  · rw [range_comp, hqr, ← hCr, ← image_univ, ← image_sdiff hC.injective]
    exact hcpt _ ((isOpen_lt (continuous_abs.comp hc2) continuous_const).isClosed_compl.inter
      isClosed_univ |> fun h => by simpa [compl_eq_univ_sdiff] using h)
  · simp only [Function.comp_apply, hCT, q]
    constructor
    · intro h
      rcases max_choice ‖(p.1 : ℂ)‖ |squeeze 2 p.2 / 4| with e | e
      · exact e.symm.trans h
      · linarith [hsq p.2, e.symm.trans h]
    · intro h
      rw [h]
      exact max_eq_left (by linarith [hsq p.2])
  · exact hcβ (q p) hp (hsq p.2).le
  · rintro x ⟨hx, hxT⟩
    have hsub : range (C ∘ q) ⊆ C '' {p : closedBall (0 : ℂ × ℝ) 1 | |(p : ℂ × ℝ).2| ≤ 1 / 2} := by
      rw [range_comp, hqr]
      exact image_mono fun p hp => mem_ofPred.2 (le_of_lt (mem_ofPred.1 hp))
    obtain ⟨p, hp, rfl⟩ := closure_minimal hsub
      (hcpt _ (isClosed_le (continuous_abs.comp hc2) continuous_const)) hx
    rw [hCT] at hxT
    have h1 : ‖(p : ℂ × ℝ).1‖ = 1 := by
      rcases max_choice ‖(p : ℂ × ℝ).1‖ |(p : ℂ × ℝ).2| with e | e
      · exact e.symm.trans hxT
      · linarith [mem_ofPred.1 hp, e.symm.trans hxT]
    exact ⟨p, ⟨mem_sphere_zero_iff_norm.2 h1, by linarith [(abs_le.1 (mem_ofPred.1 hp)).1],
      by linarith [(abs_le.1 (mem_ofPred.1 hp)).2]⟩, (hcβ p h1 hp).symm⟩
  · rw [hopen, ← hCr, ← image_univ, ← image_sdiff hC.injective, ← image_union]
    congr 1
    ext p
    have := abs_le.1 ((norm_snd_le (p : ℂ × ℝ)).trans (mem_closedBall_zero_iff.1 p.2))
    simp only [mem_sdiff, mem_univ, true_and, mem_ofPred_eq, mem_union, mem_Icc, not_lt, le_abs]
    constructor
    · rintro (h | h)
      exacts [Or.inl ⟨h, this.2⟩, Or.inr ⟨this.1, by linarith⟩]
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      exacts [Or.inl h, Or.inr (by linarith)]
  · refine (disjoint_image_iff hC.injective).2 (disjoint_left.2 fun p hp hp' => ?_)
    linarith [hp.1, hp'.2]
  · refine box (1 / 4) 1 (by norm_num) (by norm_num) le_rfl _ fun p hp => ?_
    rw [mem_union, ← hlevel 1 (by norm_num), hC.injective.mem_set_image, hCT, mem_ofPred_eq]
    have h2 : |(p : ℂ × ℝ).2| = (p : ℂ × ℝ).2 := abs_of_pos (by linarith [hp.1])
    rw [h2]
    constructor
    · rintro (h | h)
      · rcases max_choice ‖(p : ℂ × ℝ).1‖ (p : ℂ × ℝ).2 with e | e
        exacts [Or.inl (e.symm.trans h), Or.inr (Or.inr (e.symm.trans h))]
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      exacts [Or.inl (by rw [h]; exact max_eq_left hp.2), Or.inr h,
        Or.inl (by rw [h]; exact max_eq_right (hz p))]
  · refine box (-1) (-1 / 4) le_rfl (by norm_num) (by norm_num) _ fun p hp => ?_
    rw [mem_union, ← hlevel (-1) (by norm_num), hC.injective.mem_set_image, hCT, mem_ofPred_eq]
    have h2 : |(p : ℂ × ℝ).2| = -(p : ℂ × ℝ).2 := abs_of_neg (by linarith [hp.2])
    rw [h2]
    constructor
    · rintro (h | h)
      · rcases max_choice ‖(p : ℂ × ℝ).1‖ (-(p : ℂ × ℝ).2) with e | e
        exacts [Or.inl (e.symm.trans h), Or.inr (Or.inl (by linarith [e.symm.trans h]))]
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      exacts [Or.inl (by rw [h]; exact max_eq_left (by linarith [hp.1])),
        Or.inl (by rw [h, neg_neg]; exact max_eq_right (hz p)), Or.inr h]
  · rw [← hlevel 1 (by norm_num)]
    exact image_mono fun p hp => by
      rw [mem_ofPred_eq] at hp ⊢
      rw [hp]
      norm_num
  · rw [← hlevel (-1) (by norm_num)]
    exact image_mono fun p hp => by
      rw [mem_ofPred_eq] at hp ⊢
      rw [hp]
      norm_num

/-- Two balls that meet in a disc of both spheres make a ball. -/
theorem nonempty_homeomorph_union {A B TA TB : Set X} (hA : IsBallPair (ℂ × ℝ) A TA)
    (hB : IsBallPair (ℂ × ℝ) B TB) {e : ℂ → X} (he : ContinuousOn e (closedBall 0 1))
    (hei : InjOn e (closedBall 0 1)) (hAB : A ∩ B = e '' closedBall 0 1)
    (hA' : A ∩ B ⊆ TA) (hB' : A ∩ B ⊆ TB) :
    Nonempty (↥(A ∪ B) ≃ₜ closedBall (0 : ℂ × ℝ) 1) := by
  have hem : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ A ∩ B := fun z hz => hAB ▸ mem_image_of_mem e hz
  obtain ⟨a, -, hae⟩ := exists_ballChart_of_disc hA he hei fun z hz =>
    ⟨(hem z hz).1, hA' (hem z hz)⟩
  obtain ⟨b, -, hbe⟩ := exists_ballChart_of_disc hB he hei fun z hz =>
    ⟨(hem z hz).2, hB' (hem z hz)⟩
  have hmem : ∀ (p : closedBall (0 : ℂ × ℝ) 1) (h : ℝ), |h| ≤ 1 →
      ((p : ℂ × ℝ).1, h) ∈ closedBall (0 : ℂ × ℝ) 1 := fun p h hh => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
    exact max_le ((norm_fst_le (p : ℂ × ℝ)).trans (mem_closedBall_zero_iff.1 p.2)) hh
  have hh : ∀ p : closedBall (0 : ℂ × ℝ) 1, |(p : ℂ × ℝ).2| ≤ 1 := fun p => by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le (p : ℂ × ℝ)).trans (mem_closedBall_zero_iff.1 p.2)
  let up : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ × ℝ) 1 := fun p =>
    ⟨_, hmem p (max (2 * (p : ℂ × ℝ).2 - 1) (-1)) (abs_le.2 ⟨le_max_right _ _,
      max_le (by linarith [(abs_le.1 (hh p)).2]) (by norm_num)⟩)⟩
  let down : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ × ℝ) 1 := fun p =>
    ⟨_, hmem p (max (-2 * (p : ℂ × ℝ).2 - 1) (-1)) (abs_le.2 ⟨le_max_right _ _,
      max_le (by linarith [(abs_le.1 (hh p)).1]) (by norm_num)⟩)⟩
  classical
  let φ : closedBall (0 : ℂ × ℝ) 1 → ↥(A ∪ B) := fun p => if 0 ≤ (p : ℂ × ℝ).2 then
    ⟨a (up p), Or.inl (a (up p)).2⟩ else ⟨b (down p), Or.inr (b (down p)).2⟩
  have hzero : ∀ p : closedBall (0 : ℂ × ℝ) 1, (p : ℂ × ℝ).2 = 0 →
      (a (up p) : X) = b (down p) := fun p hp => by
    rw [hae (up p) (by simp [up, hp]), hbe (down p) (by simp [down, hp])]
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk (f := fun p => (φ p : X)) ?_ fun p => (φ p).2
    have : (fun p => (φ p : X)) = fun p : closedBall (0 : ℂ × ℝ) 1 =>
        if 0 ≤ (p : ℂ × ℝ).2 then (a (up p) : X) else b (down p) :=
      funext fun p => by simp only [φ]; split_ifs <;> rfl
    rw [this]
    exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_const (by fun_prop)
      fun p hp => hzero p hp.symm
  have hφi : Function.Injective φ := by
    intro p q h
    have h' := congrArg (fun x : ↥(A ∪ B) => (x : X)) h
    have key : ∀ p q : closedBall (0 : ℂ × ℝ) 1, 0 ≤ (p : ℂ × ℝ).2 → ¬0 ≤ (q : ℂ × ℝ).2 →
        (a (up p) : X) ≠ b (down q) := by
      intro p q hp hq he'
      have hI : (b (down q) : X) ∈ A ∩ B := ⟨he' ▸ (a (up p)).2, (b (down q)).2⟩
      rw [hAB] at hI
      obtain ⟨z, hz, hzb⟩ := hI
      let r : closedBall (0 : ℂ × ℝ) 1 := ⟨(z, -1), by
        rw [mem_closedBall_zero_iff, Prod.norm_def]
        simpa using mem_closedBall_zero_iff.1 hz⟩
      have hr : b r = b (down q) := Subtype.ext ((hbe r rfl).trans hzb)
      have h2 := congrArg (fun x : closedBall (0 : ℂ × ℝ) 1 => (x : ℂ × ℝ).2) (b.injective hr)
      simp only [down, r] at h2
      rw [max_eq_left (by linarith [not_le.1 hq])] at h2
      linarith [not_le.1 hq]
    by_cases hp : 0 ≤ (p : ℂ × ℝ).2 <;> by_cases hq : 0 ≤ (q : ℂ × ℝ).2 <;>
      simp only [φ, if_pos, if_neg, hp, hq, not_false_iff] at h'
    · have := congrArg Subtype.val (a.injective (Subtype.ext h'))
      simp only [up, Prod.mk.injEq, max_eq_left (show (-1 : ℝ) ≤ 2 * (p : ℂ × ℝ).2 - 1 by linarith),
        max_eq_left (show (-1 : ℝ) ≤ 2 * (q : ℂ × ℝ).2 - 1 by linarith)] at this
      exact Subtype.ext (Prod.ext this.1 (by linarith [this.2]))
    · exact absurd h' (key p q hp hq)
    · exact absurd h'.symm (key q p hq hp)
    · have := congrArg Subtype.val (b.injective (Subtype.ext h'))
      simp only [down, Prod.mk.injEq,
        max_eq_left (show (-1 : ℝ) ≤ -2 * (p : ℂ × ℝ).2 - 1 by linarith [not_le.1 hp]),
        max_eq_left (show (-1 : ℝ) ≤ -2 * (q : ℂ × ℝ).2 - 1 by linarith [not_le.1 hq])] at this
      exact Subtype.ext (Prod.ext this.1 (by linarith [this.2]))
  have hφs : Function.Surjective φ := by
    rintro ⟨x, hx | hx⟩
    · let r := a.symm ⟨x, hx⟩
      have hr := abs_le.1 (hh r)
      refine ⟨⟨_, hmem r (((r : ℂ × ℝ).2 + 1) / 2) (abs_le.2 ⟨by linarith, by linarith⟩)⟩, ?_⟩
      refine Subtype.ext ?_
      simp only [φ, if_pos (show (0 : ℝ) ≤ ((r : ℂ × ℝ).2 + 1) / 2 by linarith)]
      have hu : ∀ hm, up ⟨((r : ℂ × ℝ).1, ((r : ℂ × ℝ).2 + 1) / 2), hm⟩ = r := fun hm =>
        Subtype.ext (Prod.ext rfl (by simp only [up]; rw [max_eq_left (by linarith)]; ring))
      rw [hu, a.apply_symm_apply]
    · let r := b.symm ⟨x, hx⟩
      have hr := abs_le.1 (hh r)
      let p : closedBall (0 : ℂ × ℝ) 1 :=
        ⟨_, hmem r (-((r : ℂ × ℝ).2 + 1) / 2) (abs_le.2 ⟨by linarith, by linarith⟩)⟩
      have hd : down p = r := Subtype.ext (Prod.ext rfl (by
        simp only [down, p]; rw [max_eq_left (by linarith)]; ring))
      refine ⟨p, Subtype.ext ?_⟩
      by_cases hp : 0 ≤ (p : ℂ × ℝ).2
      · simp only [φ, if_pos hp]
        rw [hzero p (le_antisymm (by simp only [p]; linarith) hp), hd, b.apply_symm_apply]
      · simp only [φ, if_neg hp, hd, r, b.apply_symm_apply]
  exact ⟨(hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφi, hφs⟩)).symm⟩

end SkeinStructure.Guts

end
