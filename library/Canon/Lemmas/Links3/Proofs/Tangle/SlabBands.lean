/-
Slab loops and slab bands side by side, compared with framed knots and tensor products of tangles.
-/
import Canon.Lemmas.Knot.Framed
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabJuxtaposition
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLoop
import Canon.Tangle.Product

/-!
# Slab loops and slab bands side by side

A framed loop of the open slab is a framed knot in the open slab.  The curves of two bands together
are the curves of a tensor product of tangles, if the two tangles lie side by side.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Published3.Links.SlabBands

/-- A framed loop of the open slab, with period `1`, is a framed knot in space, with period `2π`,
that lies in the open slab. -/
theorem isSlabLoop_iff {C V : ℝ → EuclideanSpace ℝ (Fin 3)} :
    Canon.IsSlabLoop C V ↔ ∃ L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, C t = L.toFun 0 (2 * π * t)) ∧ (∀ t, V t = L.framing 0 (2 * π * t)) ∧
        ∀ t, L.toFun 0 t 2 ∈ Ioo (0 : ℝ) 1 := by
  have hπ : (2 * π) ≠ 0 := by positivity
  constructor
  · intro h
    have hd : ∀ t, deriv (fun s => C ((2 * π)⁻¹ * s)) t = (2 * π)⁻¹ • deriv C ((2 * π)⁻¹ * t) :=
      fun t => deriv_comp_mul_left _ _ _
    have hp : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, Periodic f 1 →
        Periodic (fun t => f ((2 * π)⁻¹ * t)) (2 * π) := fun hf t => by
      simp only [mul_add, inv_mul_cancel₀ hπ, hf _]
    refine ⟨Knot.FramedLink.ofContDiff (fun _ t => C ((2 * π)⁻¹ * t)) (fun _ t => V ((2 * π)⁻¹ * t))
      (fun _ => h.contDiff.comp (contDiff_const.mul contDiff_id)) (fun _ => hp h.periodic)
      (fun _ t h0 => ?_) (fun i j s t hst => ⟨Subsingleton.elim _ _, ?_⟩)
      (fun _ => h.contDiff_field.comp (contDiff_const.mul contDiff_id))
      (fun _ => hp h.periodic_field) (fun _ t c hc => ?_), fun t => ?_, fun t => ?_,
      fun t => h.mem_slab _⟩
    · rw [hd] at h0
      have := LinearIndependent.pair_iff.1 (h.independent ((2 * π)⁻¹ * t)) (2 * π)⁻¹ 0
        (by rw [h0]; simp)
      exact inv_ne_zero hπ this.1
    · obtain ⟨k, hk⟩ := h.eq_imp _ _ hst
      refine ⟨-k, ?_⟩
      field_simp at hk
      push_cast
      linarith
    · rw [hd] at hc
      have := LinearIndependent.pair_iff.1 (h.independent ((2 * π)⁻¹ * t)) (c * (2 * π)⁻¹) (-1)
        (by rw [hc]; module)
      norm_num at this
    · exact congrArg C (by field_simp)
    · exact congrArg V (by field_simp)
  · rintro ⟨L, hC, hV, h2⟩
    obtain rfl : C = fun t => L.toFun 0 (2 * π * t) := funext hC
    obtain rfl : V = fun t => L.framing 0 (2 * π * t) := funext hV
    have hd : ∀ t, deriv (fun s => L.toFun 0 (2 * π * s)) t =
        (2 * π) • deriv (L.toFun 0) (2 * π * t) := fun t => deriv_comp_mul_left _ _ _
    have hp : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, Periodic f (2 * π) →
        Periodic (fun t => f (2 * π * t)) 1 := fun hf t => by
      simp only [mul_add, mul_one, hf _]
    exact
    { contDiff := (L.contDiff 0).comp (contDiff_const.mul contDiff_id)
      contDiff_field := (L.contDiff_framing 0).comp (contDiff_const.mul contDiff_id)
      periodic := hp (L.periodic 0)
      periodic_field := hp (L.periodic_framing 0)
      independent := fun t => by
        rw [hd]
        refine (LinearIndependent.pair_iff' (smul_ne_zero hπ (L.deriv_ne_zero 0 _))).2 fun c hc =>
          L.not_tangent 0 (2 * π * t) (c * (2 * π)) ?_
        rw [← hc, smul_smul]
      eq_imp := fun s t hst => by
        obtain ⟨-, k, hk⟩ := L.injective' 0 0 _ _ hst
        refine ⟨-k, mul_left_cancel₀ hπ ?_⟩
        push_cast
        linarith
      mem_slab := fun t => h2 _ }

variable {a l a' l' : ℕ}

/-- The points of a tangle lie strictly between the left and the right wall of its box. -/
theorem fst_mem_Ioo (T : TangleB a l) (c : Fin a ⊕ Fin l) {t : ℝ} (ht : t ∈ Canon.slabTimes c) :
    (Sum.elim T.arc T.circle c t).1 ∈ Ioo 0 T.width := by
  rcases c with i | j
  · obtain rfl | h0 := eq_or_lt_of_le ht.1
    · exact ⟨(T.arc_zero_mem i).1, (T.arc_zero_mem i).2.1⟩
    obtain rfl | h1 := eq_or_lt_of_le ht.2
    · exact ⟨(T.arc_one_mem i).1, (T.arc_one_mem i).2.1⟩
    exact ⟨(T.arc_mem_openBox i t ⟨h0, h1⟩).1, (T.arc_mem_openBox i t ⟨h0, h1⟩).2.1⟩
  · exact ⟨(T.circle_mem_openBox j t).1, (T.circle_mem_openBox j t).2.1⟩

/-- The oriented image of a tangle, for all its curves together. -/
theorem mem_orientedCarrier (T : TangleB a l) (q : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) :
    q ∈ T.orientedCarrier ↔ ∃ c, ∃ t ∈ Canon.slabTimes c, ∃ k : ℝ, 0 < k ∧
      q = (Sum.elim T.arc T.circle c t, k • deriv (Sum.elim T.arc T.circle c) t) := by
  simp [TangleB.orientedCarrier, Canon.slabTimes, Sum.exists]

/-- The circles of the first of two bands. -/
theorem besideCurve_circle_left {X : Type*} (γ : Fin a ⊕ Fin l → X) (γ' : Fin a' ⊕ Fin l' → X)
    (i : Fin l) : Canon.besideCurve γ γ' (.inr (Fin.castAdd l' i)) = γ (.inr i) := by
  simp [Canon.besideCurve, Canon.besideComponent]

/-- The circles of the second of two bands. -/
theorem besideCurve_circle_right {X : Type*} (γ : Fin a ⊕ Fin l → X) (γ' : Fin a' ⊕ Fin l' → X)
    (i : Fin l') : Canon.besideCurve γ γ' (.inr (Fin.natAdd l i)) = γ' (.inr i) := by
  simp [Canon.besideCurve, Canon.besideComponent]

/-- Two tangles in boxes of the same height, the second moved to the right by the width of the
first, are together a tangle, and this tangle is a tensor product of them. -/
theorem exists_isTensor_besideCurve (T₁ : TangleB a l) (T₂ : TangleB a' l')
    (h : T₁.height = T₂.height) :
    ∃ T : TangleB (a + a') (l + l'), T₁.IsTensor T₂ T ∧
      Sum.elim T.arc T.circle = Canon.besideCurve (Sum.elim T₁.arc T₁.circle)
        fun c t => Sum.elim T₂.arc T₂.circle c t + (T₁.width, 0, 0) := by
  let γ := Sum.elim T₁.arc T₁.circle
  let γ' : Fin a' ⊕ Fin l' → ℝ → ℝ × ℝ × ℝ :=
    fun c t => Sum.elim T₂.arc T₂.circle c t + (T₁.width, 0, 0)
  have hcross : ∀ c d, ∀ s ∈ Canon.slabTimes c, ∀ t ∈ Canon.slabTimes d, γ c s ≠ γ' d t := by
    intro c d s hs t ht he
    have h1 := (fst_mem_Ioo T₁ c hs).2
    have h2 := (fst_mem_Ioo T₂ d ht).1
    have h3 := congrArg Prod.fst he
    simp only [γ, γ', Prod.fst_add] at h3
    linarith
  have hd' : ∀ d t, deriv (γ' d) t = deriv (Sum.elim T₂.arc T₂.circle d) t := fun d t =>
    deriv_add_const _
  have hbox₁ : ∀ p ∈ TangleB.openBox T₁.width T₁.height,
      p ∈ TangleB.openBox (T₁.width + T₂.width) T₁.height := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1, T₂.width_pos], hp.2.2⟩
  have hbox₂ : ∀ p ∈ TangleB.openBox T₂.width T₂.height,
      p + (T₁.width, 0, 0) ∈ TangleB.openBox (T₁.width + T₂.width) T₁.height := fun p hp => by
    have := T₁.width_pos
    obtain ⟨h1, h2, h3⟩ := hp
    simp only [TangleB.openBox, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_zero, h]
    exact ⟨by linarith, by linarith, h3⟩
  have hend₁ : ∀ p ∈ TangleB.endLines T₁.width T₁.height,
      p ∈ TangleB.endLines (T₁.width + T₂.width) T₁.height := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1, T₂.width_pos], hp.2.2⟩
  have hend₂ : ∀ p ∈ TangleB.endLines T₂.width T₂.height,
      p + (T₁.width, 0, 0) ∈ TangleB.endLines (T₁.width + T₂.width) T₁.height := fun p hp => by
    have := T₁.width_pos
    obtain ⟨h1, h2, h3⟩ := hp
    simp only [TangleB.endLines, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_zero, h]
    exact ⟨by linarith, by linarith, h3⟩
  let T : TangleB (a + a') (l + l') :=
    { width := T₁.width + T₂.width
      height := T₁.height
      width_pos := add_pos T₁.width_pos T₂.width_pos
      height_pos := T₁.height_pos
      arc := fun i => Canon.besideCurve γ γ' (.inl i)
      circle := fun i => Canon.besideCurve γ γ' (.inr i)
      arc_contDiff := fun i => by
        induction i using Fin.addCases with
        | left i => rw [Canon.besideCurve_arc_left]; exact T₁.arc_contDiff i
        | right i => rw [Canon.besideCurve_arc_right]; exact (T₂.arc_contDiff i).add contDiff_const
      circle_contDiff := fun i => by
        induction i using Fin.addCases with
        | left i => rw [besideCurve_circle_left]; exact T₁.circle_contDiff i
        | right i =>
          rw [besideCurve_circle_right]; exact (T₂.circle_contDiff i).add contDiff_const
      circle_periodic := fun i => by
        induction i using Fin.addCases with
        | left i => rw [besideCurve_circle_left]; exact T₁.circle_periodic i
        | right i =>
          rw [besideCurve_circle_right]
          exact fun t => congrArg (· + _) (T₂.circle_periodic i t)
      arc_deriv_ne_zero := fun i t ht => by
        induction i using Fin.addCases with
        | left i => rw [Canon.besideCurve_arc_left]; exact T₁.arc_deriv_ne_zero i t ht
        | right i => rw [Canon.besideCurve_arc_right, hd']; exact T₂.arc_deriv_ne_zero i t ht
      circle_deriv_ne_zero := fun i t => by
        induction i using Fin.addCases with
        | left i => rw [besideCurve_circle_left]; exact T₁.circle_deriv_ne_zero i t
        | right i => rw [besideCurve_circle_right, hd']; exact T₂.circle_deriv_ne_zero i t
      arc_injective := fun i i' t ht t' ht' => by
        induction i using Fin.addCases with
        | left i =>
          induction i' using Fin.addCases with
          | left i' =>
            rw [Canon.besideCurve_arc_left, Canon.besideCurve_arc_left]
            exact fun he => (T₁.arc_injective i i' t ht t' ht' he).imp_left (congrArg _)
          | right i' =>
            rw [Canon.besideCurve_arc_left, Canon.besideCurve_arc_right]
            exact fun he => absurd he (hcross (.inl i) (.inl i') t ht t' ht')
        | right i =>
          induction i' using Fin.addCases with
          | left i' =>
            rw [Canon.besideCurve_arc_left, Canon.besideCurve_arc_right]
            exact fun he => absurd he.symm (hcross (.inl i') (.inl i) t' ht' t ht)
          | right i' =>
            rw [Canon.besideCurve_arc_right, Canon.besideCurve_arc_right]
            exact fun he => (T₂.arc_injective i i' t ht t' ht' (add_right_cancel he)).imp_left
              (congrArg _)
      circle_injective := fun i i' t ht t' ht' => by
        induction i using Fin.addCases with
        | left i =>
          induction i' using Fin.addCases with
          | left i' =>
            rw [besideCurve_circle_left, besideCurve_circle_left]
            exact fun he => (T₁.circle_injective i i' t ht t' ht' he).imp_left (congrArg _)
          | right i' =>
            rw [besideCurve_circle_left, besideCurve_circle_right]
            exact fun he => absurd he (hcross (.inr i) (.inr i') t trivial t' trivial)
        | right i =>
          induction i' using Fin.addCases with
          | left i' =>
            rw [besideCurve_circle_left, besideCurve_circle_right]
            exact fun he => absurd he.symm (hcross (.inr i') (.inr i) t' trivial t trivial)
          | right i' =>
            rw [besideCurve_circle_right, besideCurve_circle_right]
            exact fun he => (T₂.circle_injective i i' t ht t' ht' (add_right_cancel he)).imp_left
              (congrArg _)
      arc_ne_circle := fun i j t ht t' => by
        induction i using Fin.addCases with
        | left i =>
          rw [Canon.besideCurve_arc_left]
          induction j using Fin.addCases with
          | left j => rw [besideCurve_circle_left]; exact T₁.arc_ne_circle i j t ht t'
          | right j => rw [besideCurve_circle_right]; exact hcross (.inl i) (.inr j) t ht t' trivial
        | right i =>
          rw [Canon.besideCurve_arc_right]
          induction j using Fin.addCases with
          | left j =>
            rw [besideCurve_circle_left]
            exact (hcross (.inr j) (.inl i) t' trivial t ht).symm
          | right j =>
            rw [besideCurve_circle_right]
            exact fun he => T₂.arc_ne_circle i j t ht t' (add_right_cancel he)
      arc_mem_openBox := fun i t ht => by
        induction i using Fin.addCases with
        | left i => rw [Canon.besideCurve_arc_left]; exact hbox₁ _ (T₁.arc_mem_openBox i t ht)
        | right i => rw [Canon.besideCurve_arc_right]; exact hbox₂ _ (T₂.arc_mem_openBox i t ht)
      circle_mem_openBox := fun i t => by
        induction i using Fin.addCases with
        | left i => rw [besideCurve_circle_left]; exact hbox₁ _ (T₁.circle_mem_openBox i t)
        | right i => rw [besideCurve_circle_right]; exact hbox₂ _ (T₂.circle_mem_openBox i t)
      arc_zero_mem := fun i => by
        induction i using Fin.addCases with
        | left i => rw [Canon.besideCurve_arc_left]; exact hend₁ _ (T₁.arc_zero_mem i)
        | right i => rw [Canon.besideCurve_arc_right]; exact hend₂ _ (T₂.arc_zero_mem i)
      arc_one_mem := fun i => by
        induction i using Fin.addCases with
        | left i => rw [Canon.besideCurve_arc_left]; exact hend₁ _ (T₁.arc_one_mem i)
        | right i => rw [Canon.besideCurve_arc_right]; exact hend₂ _ (T₂.arc_one_mem i) }
  have hT : Sum.elim T.arc T.circle = Canon.besideCurve γ γ' := by
    funext c
    cases c <;> rfl
  refine ⟨T, ⟨h, rfl, rfl, ext fun q => ?_⟩, hT⟩
  rw [mem_orientedCarrier, hT, mem_union, mem_image, mem_orientedCarrier,
    ← (Canon.besideComponent a l a' l').exists_congr_right, Sum.exists]
  simp only [Canon.slabTimes_besideComponent, Canon.besideCurve_component, Sum.elim_inl,
    Sum.elim_inr]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, t, ht, k, hk, rfl⟩
    exact ⟨_, (mem_orientedCarrier _ _).2 ⟨c, t, ht, k, hk, rfl⟩, by rw [hd']⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨c, t, ht, k, hk, rfl⟩ := (mem_orientedCarrier _ _).1 hq
    exact ⟨c, t, ht, k, hk, by rw [hd']⟩

end Published3.Links.SlabBands
