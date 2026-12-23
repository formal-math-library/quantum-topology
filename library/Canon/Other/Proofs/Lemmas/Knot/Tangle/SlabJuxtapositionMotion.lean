import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabJuxtaposition
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStraightening

/-!
# Juxtapositions of homotopic slab bands

A slab band moved to the right by an amount that depends on the level is a slab band. Far enough
apart, homotopic bands have homotopic juxtapositions, and the amount may be changed as long as the
first band stays left of the second. Two straight bands have a straight juxtaposition, in which the
second is moved by the numbers of ends of the first near the faces.
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m n' m' a l a' l' : ℕ}

lemma contDiff_single_zero :
    ContDiff ℝ ∞ fun r : ℝ => EuclideanSpace.single (0 : Fin 3) r := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp <;> fun_prop

/-- The curves moved to the right by `L` of the level. -/
def levelShift (L : ℝ → ℝ) (γ : Fin a ⊕ Fin l → ℝ → E) (c : Fin a ⊕ Fin l) (t : ℝ) : E :=
  γ c t + EuclideanSpace.single 0 (L (γ c t 2))

/-- The fields of the moved curves. -/
def levelShiftField (L : ℝ → ℝ) (γ W : Fin a ⊕ Fin l → ℝ → E) (c : Fin a ⊕ Fin l) (t : ℝ) : E :=
  W c t + EuclideanSpace.single 0 (deriv L (γ c t 2) * W c t 2)

lemma levelShift_apply (L : ℝ → ℝ) (γ : Fin a ⊕ Fin l → ℝ → E) (c : Fin a ⊕ Fin l) (t : ℝ) :
    levelShift L γ c t 0 = γ c t 0 + L (γ c t 2) ∧ levelShift L γ c t 1 = γ c t 1 ∧
      levelShift L γ c t 2 = γ c t 2 := by
  simp [levelShift]

variable {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- A slab band moved to the right is a slab band. -/
theorem IsSlabBand.levelShift (h : IsSlabBand e γ W) {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) :
    IsSlabBand e (Canon.levelShift L γ) (levelShiftField L γ W) := by
  have hf : ∀ q : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => L q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv L q.2)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q =>
    ((hL.differentiable (by simp) q.2).hasDerivAt.hasFDerivAt).comp q hasFDerivAt_snd
  have hd : ∀ x v : E, fderiv ℝ (slabShear 1 1 fun q => L q.2) x v =
      v + EuclideanSpace.single 0 (deriv L (x 2) * v 2) := fun x v => by
    rw [(hasFDerivAt_slabShear (hf _).differentiableAt).2, (hf _).fderiv]
    ext j
    fin_cases j <;> simp [mul_comm]
  have e₁ : Canon.levelShift L γ = fun c t => slabShear 1 1 (fun q => L q.2) (γ c t) := by
    funext c t; ext j; fin_cases j <;> simp [Canon.levelShift, slabShear]
  have e₂ : levelShiftField L γ W = fun c t =>
      fderiv ℝ (slabShear 1 1 fun q => L q.2) (γ c t) (W c t) :=
    funext fun c => funext fun t => (hd _ _).symm
  rw [e₁, e₂]
  refine h.map (fun c t _ => contDiffAt_slabShear contDiffAt_const contDiffAt_const
      contDiffAt_id
      (hL.comp (contDiff_snd.comp contDiff_snd)).contDiffAt) (fun c x => slabShear_two _ _ _ x)
    (fun c t _ => injective_fderiv_slabShear one_ne_zero one_ne_zero (hf _).differentiableAt)
    (fun c d s _ t _ he => slabShear_injective one_ne_zero one_ne_zero _ he)
    ⟨fun p => rfl, ?_, ?_⟩ fun i b => ?_
  · intro j k hjk
    simp only [slabShear_zero, h.end_height, tangleBoundaryPoint_two, Prod.mk.eta,
      Equiv.apply_symm_apply, one_mul]
    exact add_lt_add_left (h.bottom_strictMono hjk) _
  · intro j k hjk
    simp only [slabShear_zero, h.end_height, tangleBoundaryPoint_two, Prod.mk.eta,
      Equiv.apply_symm_apply, one_mul]
    exact add_lt_add_left (h.top_strictMono hjk) _
  · have := h.end_field i b
    simpa [hd, this.1] using this.2

variable {e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m'} {γ' W' : Fin a' ⊕ Fin l' → ℝ → E}

/-- A smooth family moved to the right, by amounts that depend smoothly on the time and the
level. -/
theorem IsSlabFamily.levelShift {F G : Fin a ⊕ Fin l → ℝ × ℝ → E} (h : IsSlabFamily e F G)
    {L : ℝ × ℝ → ℝ} (hL : ContDiff ℝ ∞ L) :
    IsSlabFamily e
      (fun c p => Canon.levelShift (fun z => L (p.1, z)) (fun c t => F c (p.1, t)) c p.2)
      fun c p => levelShiftField (fun z => L (p.1, z)) (fun c t => F c (p.1, t))
        (fun c t => G c (p.1, t)) c p.2 := by
  have hz : ∀ c, ContDiffOn ℝ ∞ (fun p => F c p 2) (univ ×ˢ slabTimes c) := fun c =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn (h.smooth c)
  have hd : ∀ p : ℝ × ℝ, deriv (fun z => L (p.1, z)) p.2 = fderiv ℝ L p (0, 1) := fun p =>
    (((hL.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  have hs : ∀ f : ℝ × ℝ → ℝ, ∀ s : Set (ℝ × ℝ), ContDiffOn ℝ ∞ f s →
      ContDiffOn ℝ ∞ (fun p => EuclideanSpace.single (0 : Fin 3) (f p)) s := fun f s hf =>
    contDiff_single_zero.comp_contDiffOn hf
  refine ⟨fun c => (h.smooth c).add (hs _ _ (hL.comp_contDiffOn
    (contDiff_fst.contDiffOn.prodMk (hz c)))), fun c => (h.smooth_field c).add (hs _ _ ?_),
    fun u => (h.band u).levelShift (hL.comp (contDiff_const.prodMk contDiff_id))⟩
  refine ContDiffOn.mul ?_
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn (h.smooth_field c))
  have h1 : ContDiff ℝ ∞ fun q => fderiv ℝ L q (0, 1) :=
    (hL.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (h1.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk (hz c))).congr
    fun p _ => hd (p.1, F c p 2)

/-- The juxtaposition with the second band moved by `L`. -/
def besideShift (L : ℝ → ℝ)
    (p : (Fin a ⊕ Fin l → ℝ → E) × (Fin a ⊕ Fin l → ℝ → E))
    (q : (Fin a' ⊕ Fin l' → ℝ → E) × (Fin a' ⊕ Fin l' → ℝ → E)) :
    (Fin (a + a') ⊕ Fin (l + l') → ℝ → E) × (Fin (a + a') ⊕ Fin (l + l') → ℝ → E) :=
  (besideCurve p.1 (levelShift L q.1), besideCurve p.2 (levelShiftField L q.1 q.2))

namespace IsSlabFamily

variable {F G : Fin a ⊕ Fin l → ℝ × ℝ → E} {F' G' : Fin a' ⊕ Fin l' → ℝ × ℝ → E}

/-- A family of juxtapositions gives a homotopy between them. -/
lemma slabHomotopic_beside (h : IsSlabFamily e F G) (h' : IsSlabFamily e' F' G')
    {L : ℝ × ℝ → ℝ} (hL : ContDiff ℝ ∞ L)
    (hl : ∀ u, IsLeftOf (fun c t => F c (u, t))
      (Canon.levelShift (fun z => L (u, z)) fun c t => F' c (u, t)))
    {p₀ p₁ : (Fin a ⊕ Fin l → ℝ → E) × (Fin a ⊕ Fin l → ℝ → E)}
    {q₀ q₁ : (Fin a' ⊕ Fin l' → ℝ → E) × (Fin a' ⊕ Fin l' → ℝ → E)} {L₀ L₁ : ℝ → ℝ}
    (hp : ∀ c, ∀ t ∈ slabTimes c, (F c (0, t) = p₀.1 c t ∧ G c (0, t) = p₀.2 c t) ∧
      F c (1, t) = p₁.1 c t ∧ G c (1, t) = p₁.2 c t)
    (hq : ∀ c, ∀ t ∈ slabTimes c, (F' c (0, t) = q₀.1 c t ∧ G' c (0, t) = q₀.2 c t) ∧
      F' c (1, t) = q₁.1 c t ∧ G' c (1, t) = q₁.2 c t)
    (hL₀ : ∀ z, L (0, z) = L₀ z) (hL₁ : ∀ z, L (1, z) = L₁ z) :
    SlabHomotopic (besideEnds e e') (besideShift L₀ p₀ q₀) (besideShift L₁ p₁ q₁) := by
  refine ⟨_, _, h.beside (h'.levelShift hL) hl, fun c t ht => ?_⟩
  obtain ⟨c, rfl⟩ := (besideComponent a l a' l').surjective c
  rw [slabTimes_besideComponent] at ht
  simp only [besideShift, besideCurve_component]
  rcases c with c | c
  · exact hp c t ht
  · obtain ⟨⟨e₀, e₀'⟩, e₁, e₁'⟩ := hq c t ht
    simp only [Sum.elim_inr, Canon.levelShift, levelShiftField, hL₀, hL₁,
      e₀, e₀', e₁, e₁', and_self]

/-- The first coordinates of a family are bounded in compact times. -/
lemma eventually_abs_le (h : IsSlabFamily e F G) :
    ∀ᶠ C in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, ∀ t ∈ slabTimes c, |F c (u, t) 0| ≤ C := by
  have key : ∀ c, ∀ᶠ C in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |F c (u, t) 0| ≤ C := fun c => by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
        (h.smooth c).continuousOn).abs).mono (Set.prod_mono (subset_univ (Icc (0 : ℝ) 1))
          (Icc_subset_slabTimes c)))
    filter_upwards [eventually_ge_atTop C] with C' hC' u hu t ht
    exact (hC ⟨(u, t), ⟨hu, ht⟩, rfl⟩).trans hC'
  filter_upwards [eventually_all.2 key] with C hC u hu c t ht
  rcases c with i | i
  · exact hC _ u hu t ht
  · have e₁ : F (.inr i) (u, t) = F (.inr i) (u, Int.fract t) := by
      rw [← Int.self_sub_floor]
      simpa using (((h.band u).periodic i).sub_int_mul_eq ⌊t⌋ (x := t)).symm
    rw [e₁]
    exact hC _ u hu _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

end IsSlabFamily

variable {p p₀ p₁ : (Fin a ⊕ Fin l → ℝ → E) × (Fin a ⊕ Fin l → ℝ → E)}
  {q q₀ q₁ : (Fin a' ⊕ Fin l' → ℝ → E) × (Fin a' ⊕ Fin l' → ℝ → E)}

/-- Far enough apart, homotopic bands have homotopic juxtapositions. -/
theorem SlabHomotopic.eventually_beside (hp : SlabHomotopic e p₀ p₁)
    (hq : SlabHomotopic e' q₀ q₁) :
    ∀ᶠ M in atTop, IsLeftOf p₀.1 (levelShift (fun _ => M) q₀.1) ∧
      IsLeftOf p₁.1 (levelShift (fun _ => M) q₁.1) ∧
      SlabHomotopic (besideEnds e e') (besideShift (fun _ => M) p₀ q₀)
        (besideShift (fun _ => M) p₁ q₁) := by
  obtain ⟨F, G, hF, hp⟩ := hp
  obtain ⟨F', G', hF', hq⟩ := hq
  obtain ⟨C, hC, hC'⟩ := (hF.eventually_abs_le.and hF'.eventually_abs_le).exists
  filter_upwards [eventually_gt_atTop (2 * C)] with M hM
  set φ : ℝ → ℝ := Real.smoothTransition
  have hφ : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have z : φ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have o : φ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hl : ∀ u ∈ Icc (0 : ℝ) 1, IsLeftOf (fun c t => F c (u, t))
      (levelShift (fun _ => M) fun c t => F' c (u, t)) := fun u hu c d s hs t ht _ => by
    rw [(levelShift_apply _ _ _ _).1]
    linarith [abs_le.1 (hC u hu c s hs), abs_le.1 (hC' u hu d t ht)]
  refine ⟨fun c d s hs t ht he => ?_, fun c d s hs t ht he => ?_,
    (hF.comp_time (φ := φ) Real.smoothTransition.contDiff).slabHomotopic_beside
      (hF'.comp_time (φ := φ) Real.smoothTransition.contDiff) (L := fun _ => M) contDiff_const
      (fun u => hl _ (hφ u)) (fun c t ht => by simpa [z, o] using hp c t ht)
      (fun c t ht => by simpa [z, o] using hq c t ht) (fun _ => rfl) fun _ => rfl⟩
  · have := hl 0 ⟨le_rfl, zero_le_one⟩ c d s hs t ht
    simp only [levelShift, (hp c s hs).1.1, (hq d t ht).1.1] at this he ⊢
    exact this he
  · have := hl 1 ⟨zero_le_one, le_rfl⟩ c d s hs t ht
    simp only [levelShift, (hp c s hs).2.1, (hq d t ht).2.1] at this he ⊢
    exact this he

/-- The amount by which the second band is moved may be changed, as long as the first stays left of
it. -/
theorem slabHomotopic_besideShift (h : IsSlabBand e p.1 p.2) (h' : IsSlabBand e' q.1 q.2)
    {L₀ L₁ : ℝ → ℝ} (hL₀ : ContDiff ℝ ∞ L₀) (hL₁ : ContDiff ℝ ∞ L₁)
    (hl₀ : IsLeftOf p.1 (levelShift L₀ q.1)) (hl₁ : IsLeftOf p.1 (levelShift L₁ q.1)) :
    SlabHomotopic (besideEnds e e') (besideShift L₀ p q) (besideShift L₁ p q) := by
  obtain ⟨F, G, hF, hF₀⟩ := SlabHomotopic.refl h
  obtain ⟨F', G', hF', hF'₀⟩ := SlabHomotopic.refl h'
  have hI : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine (hF.comp_time (φ := fun _ => 0) contDiff_const).slabHomotopic_beside
    (hF'.comp_time (φ := fun _ => 0) contDiff_const)
    (L := fun x => L₀ x.2 + Real.smoothTransition x.1 * (L₁ x.2 - L₀ x.2))
    ((hL₀.comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hL₁.comp contDiff_snd).sub (hL₀.comp contDiff_snd))))
    (fun u c d s hs t ht he => ?_) (fun c t ht => ⟨(hF₀ c t ht).1, (hF₀ c t ht).1⟩)
    (fun c t ht => ⟨(hF'₀ c t ht).1, (hF'₀ c t ht).1⟩)
    (fun z => by simp [Real.smoothTransition.zero])
    fun z => by simp [Real.smoothTransition.one]
  simp [(hF₀ c s hs).1.1, (hF'₀ d t ht).1.1, levelShift] at he ⊢
  have h₀ := hl₀ c d s hs t ht (by simpa [levelShift] using he)
  have h₁ := hl₁ c d s hs t ht (by simpa [levelShift] using he)
  simp [levelShift] at h₀ h₁
  obtain ⟨hu₀, hu₁⟩ := hI u
  rcases eq_or_lt_of_le hu₀ with hu | hu
  · rw [← hu]
    linarith
  · nlinarith [mul_lt_mul_of_pos_left h₁ hu,
      mul_le_mul_of_nonneg_left h₀.le (sub_nonneg.2 hu₁)]

/-- Near the faces a straight band consists of its end lines. -/
lemma IsStraightBand.exists_face (h : IsStraightBand e γ W) :
    ∃ δ > 0, δ ≤ 1 / 4 ∧ ∀ c, ∀ t ∈ slabTimes c, (γ c t 2 < δ → ∃ j : Fin n, γ c t 0 = j + 1) ∧
      (1 - δ < γ c t 2 → ∃ j : Fin m, γ c t 0 = j + 1) := by
  obtain ⟨η, hη, hs⟩ := h.straight
  obtain ⟨F, G, hF, h₀⟩ := SlabHomotopic.refl (p := (γ, W)) h.toIsSlabBand
  obtain ⟨c₀, hc₀, hfar⟩ :=
    hF.exists_faceDistance (η := min η (1 / 4)) (lt_min hη (by norm_num))
  refine ⟨min c₀ (1 / 4), lt_min hc₀ (by norm_num), min_le_right _ _, fun c t ht => ?_⟩
  have e₀ : γ c t = F c (0, t) := (h₀ c t ht).1.1.symm
  rcases c with i | i
  · by_cases hb : ∀ b, min η (1 / 4) ≤ slabEndParam b t
    · have := (hfar 0 ⟨le_rfl, zero_le_one⟩).1 i t ht hb
      rw [← e₀] at this
      exact ⟨fun h => absurd this.1 (not_le.2 (h.trans_le (min_le_left _ _))),
        fun h => absurd this.2 (not_le.2 (lt_of_le_of_lt
          (by linarith [min_le_left c₀ (1 / 4)]) h))⟩
    · push Not at hb
      obtain ⟨b, hb⟩ := hb
      have hb' : |t - ((b : ℕ) : ℝ)| < η := by
        refine lt_of_le_of_lt (le_of_eq ?_) (hb.trans_le (min_le_left _ _))
        rw [← abs_of_nonneg (slabEndParam_mem_Icc ht).1, slabEndParam, abs_mul,
          show |endDir b| = 1 by fin_cases b <;> norm_num [endDir], one_mul]
      have hq := (slabEndParam_mem_Icc (b := b) ht).1
      have hq' := hb.trans_le (min_le_right η (1 / 4))
      have hmin := min_le_right c₀ (1 / 4)
      rw [(hs i b t hb').1]
      generalize min c₀ (1 / 4) = δ' at hmin ⊢
      rcases e (i, b) with j | j <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        simp [endLine, tangleBoundaryPoint, faceSign] at h ⊢ <;>
        first | exact ⟨j, rfl⟩ | linarith
  · have := (hfar 0 ⟨le_rfl, zero_le_one⟩).2 i t
    rw [← e₀] at this
    exact ⟨fun h => absurd this.1 (not_le.2 (h.trans_le (min_le_left _ _))),
      fun h => absurd this.2 (not_le.2 (lt_of_le_of_lt
        (by linarith [min_le_left c₀ (1 / 4)]) h))⟩

/-- Straight bands have a straight juxtaposition. -/
theorem IsStraightBand.exists_beside (h : IsStraightBand e γ W)
    (h' : IsStraightBand e' γ' W') :
    ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ (∃ δ > 0, (∀ z < δ, L z = n) ∧ ∀ z > 1 - δ, L z = m) ∧
      IsLeftOf γ (Canon.levelShift L γ') ∧
      IsStraightBand (besideEnds e e') (besideShift L (γ, W) (γ', W')).1
        (besideShift L (γ, W) (γ', W')).2 := by
  obtain ⟨F, G, hF, h₀⟩ := SlabHomotopic.refl (p := (γ, W)) h.toIsSlabBand
  obtain ⟨F', G', hF', h₀'⟩ := SlabHomotopic.refl (p := (γ', W')) h'.toIsSlabBand
  obtain ⟨C, ⟨hC, hC'⟩, hCn⟩ := ((hF.eventually_abs_le.and hF'.eventually_abs_le).and
    (eventually_ge_atTop ((n : ℝ) + m))).exists
  obtain ⟨δ₁, hδ₁, hδ₁', hf⟩ := h.exists_face
  obtain ⟨δ₂, hδ₂, -, hf'⟩ := h'.exists_face
  set δ := min δ₁ δ₂
  have hδ : 0 < δ ∧ δ ≤ 1 / 4 := ⟨lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁'⟩
  set M := 2 * C + 1
  set w : ℝ → ℝ := fun z => Real.smoothTransition (2 - 2 * z / δ) with hw
  have hw₁ : ∀ z ≤ δ / 2, w z = 1 := fun z hz => Real.smoothTransition.one_of_one_le (by
    have : 2 * z / δ ≤ 1 := by rw [div_le_one hδ.1]; linarith
    linarith)
  have hw₀ : ∀ z, δ ≤ z → w z = 0 := fun z hz => Real.smoothTransition.zero_of_nonpos (by
    have : 2 ≤ 2 * z / δ := by rw [le_div_iff₀ hδ.1]; linarith
    linarith)
  have hwI : ∀ z, w z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hwc : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const δ))
  set L : ℝ → ℝ := fun z => M + w z * (n - M) + w (1 - z) * (m - M) with hL
  have hLc : ContDiff ℝ ∞ L := (contDiff_const.add (hwc.mul contDiff_const)).add
    ((hwc.comp (contDiff_const.sub contDiff_id)).mul contDiff_const)
  have hn : (n : ℝ) ≤ M := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hm : (m : ℝ) ≤ M := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hLn : ∀ z < δ / 2, L z = n := fun z hz => by
    simp [hL, hw₁ z hz.le, hw₀ (1 - z) (by linarith [hδ.1, hδ.2])]
  have hLm : ∀ z > 1 - δ / 2, L z = m := fun z hz => by
    simp [hL, hw₁ (1 - z) (by linarith), hw₀ z (by linarith [hδ.1, hδ.2])]
  have hl : IsLeftOf γ (Canon.levelShift L γ') := fun c d s hs t ht he => by
    rw [(levelShift_apply _ _ _ _).2.2] at he
    rw [(levelShift_apply _ _ _ _).1, ← he]
    set z := γ c s 2
    have hd : ∀ z, z < δ → z < δ₁ ∧ z < δ₂ := fun z hz => lt_min_iff.1 hz
    by_cases h0 : z < δ
    · obtain ⟨j, hj⟩ := (hf c s hs).1 (hd z h0).1
      obtain ⟨k, hk⟩ := (hf' d t ht).1 (he ▸ (hd z h0).2)
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
      have : (n : ℝ) ≤ L z := by
        simp only [hL, hw₀ (1 - z) (by linarith [hδ.2]), zero_mul, add_zero]
        obtain ⟨h1, h2⟩ := hwI z
        nlinarith
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      rw [hj, hk]
      linarith
    by_cases h1 : 1 - z < δ
    · obtain ⟨j, hj⟩ := (hf c s hs).2 (by linarith [(hd _ h1).1])
      obtain ⟨k, hk⟩ := (hf' d t ht).2 (by rw [← he]; linarith [(hd _ h1).2])
      have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      have : (m : ℝ) ≤ L z := by
        simp only [hL, hw₀ z (not_lt.1 h0), zero_mul, add_zero]
        obtain ⟨h1', h2⟩ := hwI (1 - z)
        nlinarith
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      rw [hj, hk]
      linarith
    simp only [hL, hw₀ z (not_lt.1 h0), hw₀ (1 - z) (not_lt.1 h1), zero_mul, add_zero]
    have h1 := hC 0 ⟨le_rfl, zero_le_one⟩ c s hs
    have h2 := hC' 0 ⟨le_rfl, zero_le_one⟩ d t ht
    rw [(h₀ c s hs).1.1] at h1
    rw [(h₀' d t ht).1.1] at h2
    linarith [abs_le.1 h1, abs_le.1 h2]
  have hband := h.toIsSlabBand.beside (h'.toIsSlabBand.levelShift hLc) hl
  obtain ⟨η, hη, hs⟩ := h.straight
  obtain ⟨η', hη', hs'⟩ := h'.straight
  have hz : ∀ d, ContDiff ℝ ∞ fun t => γ' d t 2 := fun d =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (h'.contDiff d)
  refine ⟨L, hLc, ⟨δ / 2, half_pos hδ.1, hLn, hLm⟩, hl, hband, fun c => ?_, fun c => ?_,
    min η (min η' (δ / 4)), lt_min hη (lt_min hη' (by linarith [hδ.1])), fun i b t ht => ?_⟩
  · obtain ⟨c, rfl⟩ := (besideComponent a l a' l').surjective c
    simp only [besideShift, besideCurve_component]
    rcases c with c | c
    exacts [h.contDiff c, (h'.contDiff c).add (contDiff_single_zero.comp (hLc.comp (hz c)))]
  · obtain ⟨c, rfl⟩ := (besideComponent a l a' l').surjective c
    simp only [besideShift, besideCurve_component]
    rcases c with c | c
    exacts [h.contDiff_field c, (h'.contDiff_field c).add (contDiff_single_zero.comp
      ((((contDiff_infty_iff_deriv.1 hLc).2).comp (hz c)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (h'.contDiff_field c))))]
  · simp only [lt_min_iff] at ht
    induction i using Fin.addCases with
    | left i =>
      simp only [besideShift, besideCurve_arc_left, besideEnds_left]
      obtain ⟨e₁, e₂⟩ := hs i b t ht.1
      refine ⟨e₁.trans ?_, e₂⟩
      rcases e (i, b) with x | x <;> simp [endLine, tangleBoundaryPoint, faceSign]
    | right i =>
      simp only [besideShift, besideCurve_arc_right, besideEnds_right, Canon.levelShift,
        levelShiftField]
      obtain ⟨e₁, e₂⟩ := hs' i b t ht.2.1
      refine ⟨?_, by simp [e₂, sightVector]⟩
      have hle := slabEndParam_le_of_abs ht.2.2
      have hd := hδ.1
      rw [e₁]
      rcases e' (i, b) with x | x <;>
        simp only [endLine, tangleBoundaryPoint, faceSign, Sum.map_inl, Sum.map_inr, Sum.elim_inl,
          Sum.elim_inr]
      · rw [hLn _ (by simp; linarith)]
        ext k; fin_cases k <;> simp; ring
      · rw [hLm _ (by simp; linarith)]
        ext k; fin_cases k <;> simp; ring

end Canon
