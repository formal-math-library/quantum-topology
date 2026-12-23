import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Stack
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TimeChange

/-!
# Isotopies of stacked cobordisms

Isotopy fixed near the ends is an equivalence, passes to stacks, and contains the changes of time.
Hence stacking is associative up to isotopy and the product cobordisms are its units.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkCobordism

open Product (form form_apply)

variable {L₀ L₁ L₂ L₃ : Link}

/-- A diffeomorphism carrying one oriented surface onto another has an inverse that carries the
second onto the first. -/
theorem isPositiveFrame_symm {S S' : LinkCobordism L₀ L₁} {e : SpaceTime ≃ SpaceTime}
    (he : Differentiable ℝ e) (he' : Differentiable ℝ e.symm) (himg : e '' S.carrier = S'.carrier)
    (hpos : ∀ p u v, S.IsPositiveFrame p u v →
      S'.IsPositiveFrame (e p) (fderiv ℝ e p u) (fderiv ℝ e p v))
    {q u v : SpaceTime} (h : S'.IsPositiveFrame q u v) :
    S.IsPositiveFrame (e.symm q) (fderiv ℝ e.symm q u) (fderiv ℝ e.symm q v) := by
  obtain ⟨p, hp, rfl⟩ : q ∈ e '' S.carrier := himg ▸ mem_carrier_of_isPositiveFrame S' h
  obtain ⟨hu, hv⟩ := mem_tangentSpan_of_isPositiveFrame S' h
  rw [← himg] at hu hv
  rw [mem_tangentSpan_image_iff he he'] at hu hv
  simp only [Equiv.symm_apply_apply] at hu hv ⊢
  refine (S.isPositiveFrame_or_swap hp hu hv ?_).resolve_right fun hsw => ?_
  · have h' := linearIndependent_of_isPositiveFrame S' h
    rw [LinearIndependent.pair_iff] at h' ⊢
    intro a b hab
    refine h' a b ?_
    have := congrArg (fderiv ℝ e p) hab
    simpa [map_add, map_smul, EndFixed.fderiv_apply_fderiv_symm he he'] using this
  · have h2 := hpos _ _ _ hsw
    rw [EndFixed.fderiv_apply_fderiv_symm he he', EndFixed.fderiv_apply_fderiv_symm he he'] at h2
    exact not_isPositiveFrame_swap S' h h2

namespace IsIsotopicRelCollars

variable {S S' S'' : LinkCobordism L₀ L₁}

/-- Isotopy fixed near the ends is isotopy relative to the boundary. -/
theorem isIsotopicRelBoundary (h : S.IsIsotopicRelCollars S') : S.IsIsotopicRelBoundary S' := by
  obtain ⟨F, hF, hG, h0, ⟨ε, hε, hfix⟩, himg, hpos⟩ := h
  refine ⟨F, hF, hG, h0, fun s x => ⟨hfix s _ ?_, hfix s _ ?_⟩, fun s p => ?_, himg, hpos⟩
  · exact fun hm => absurd hm.1 (not_le.2 hε)
  · exact fun hm => by linarith [show (1 : ℝ) ≤ 1 - ε from hm.2]
  · by_cases hp : p.2 ∈ Icc ε (1 - ε)
    · have hq : (F s p).2 ∈ Icc ε (1 - ε) := by
        by_contra hq
        have := (F s).injective (hfix s _ hq)
        rw [this] at hq
        exact hq hp
      exact iff_of_true ⟨by linarith [hq.1], by linarith [hq.2]⟩
        ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · rw [hfix s p hp]

/-- Every cobordism is isotopic to itself. -/
theorem refl (S : LinkCobordism L₀ L₁) : S.IsIsotopicRelCollars S :=
  ⟨fun _ => Equiv.refl SpaceTime, contDiff_snd, contDiff_snd, rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, by simp, fun p u v h => by simpa using h⟩

/-- Isotopy fixed near the ends is symmetric. -/
theorem symm (h : S.IsIsotopicRelCollars S') : S'.IsIsotopicRelCollars S := by
  obtain ⟨F, hF, hG, h0, ⟨ε, hε, hfix⟩, himg, hpos⟩ := h
  refine ⟨fun s => (F s).symm, hG, by simpa using hF, by simp [h0],
    ⟨ε, hε, fun s p hp => (F s).symm_apply_eq.2 (hfix s p hp).symm⟩,
    by rw [← himg]; simp [← Set.image_comp], fun q u v h => ?_⟩
  exact isPositiveFrame_symm ((contDiff_apply_one hF).differentiable (by simp))
    ((contDiff_symm_apply_one hG).differentiable (by simp)) himg hpos h

/-- Isotopy fixed near the ends is transitive. -/
theorem trans (h : S.IsIsotopicRelCollars S') (h' : S'.IsIsotopicRelCollars S'') :
    S.IsIsotopicRelCollars S'' := by
  obtain ⟨F, hF, hG, h0, ⟨ε, hε, hfix⟩, himg, hpos⟩ := h
  obtain ⟨F', hF', hG', h0', ⟨ε', hε', hfix'⟩, himg', hpos'⟩ := h'
  refine ⟨fun s => (F s).trans (F' s), hF'.comp (contDiff_fst.prodMk hF),
    hG.comp (contDiff_fst.prodMk hG'), by simp [h0, h0'],
    ⟨min ε ε', lt_min hε hε', fun s p hp => ?_⟩, ?_, fun p u v h => ?_⟩
  · rw [Equiv.trans_apply, hfix s p fun hm => hp ⟨(min_le_left _ _).trans hm.1,
      hm.2.trans (by linarith [min_le_left ε ε'])⟩]
    exact hfix' s p fun hm => hp ⟨(min_le_right _ _).trans hm.1,
      hm.2.trans (by linarith [min_le_right ε ε'])⟩
  · rw [Equiv.coe_trans, Set.image_comp, himg, himg']
  · rw [Equiv.coe_trans, fderiv_comp p ((contDiff_apply_one hF').differentiable (by simp) _)
      ((contDiff_apply_one hF).differentiable (by simp) _)]
    exact hpos' _ _ _ (hpos p u v h)

end IsIsotopicRelCollars

/-! ### Stacks -/

/-- A family of diffeomorphisms carried into a half of the slab. -/
def halved (a : ℝ) (F : ℝ → SpaceTime ≃ SpaceTime) (s : ℝ) : SpaceTime ≃ SpaceTime :=
  (rescale a).trans ((F s).trans (rescale a).symm)

theorem halved_eq_self {a ε : ℝ} {F : ℝ → SpaceTime ≃ SpaceTime}
    (hfix : ∀ s p, p.2 ∉ Icc ε (1 - ε) → F s p = p) {s : ℝ} {p : SpaceTime}
    (hp : p.2 ∉ Icc ((a + ε) / 2) ((a + 1 - ε) / 2)) : halved a F s p = p := by
  rw [halved, Equiv.trans_apply, Equiv.trans_apply, hfix s _ fun hm => hp ?_,
    Equiv.symm_apply_apply]
  simp only [rescale_apply, mem_Icc] at hm
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

theorem contDiff_halved {a : ℝ} {F : ℝ → SpaceTime ≃ SpaceTime}
    (hF : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => F q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × SpaceTime => halved a F q.1 q.2 :=
  (contDiff_rescale_symm a).comp
    (hF.comp (contDiff_fst.prodMk ((contDiff_rescale a).comp contDiff_snd)))

theorem contDiff_halved_symm {a : ℝ} {F : ℝ → SpaceTime ≃ SpaceTime}
    (hG : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (F q.1).symm q.2) :
    ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (halved a F q.1).symm q.2 :=
  (contDiff_rescale_symm a).comp
    (hG.comp (contDiff_fst.prodMk ((contDiff_rescale a).comp contDiff_snd)))

theorem stretch_fderiv_halved {a : ℝ} {F : ℝ → SpaceTime ≃ SpaceTime}
    (hF : Differentiable ℝ (F 1)) (p u : SpaceTime) :
    stretch (fderiv ℝ (halved a F 1) p u) = fderiv ℝ (F 1) (rescale a p) (stretch u) := by
  have hd : DifferentiableAt ℝ (halved a F 1) p :=
    ((contDiff_rescale_symm a).differentiable (by simp) _).comp p
      ((hF _).comp p ((contDiff_rescale a).differentiable (by simp) p))
  have h1 := (hasFDerivAt_rescale a (halved a F 1 p)).comp p hd.hasFDerivAt
  rw [show rescale a ∘ halved a F 1 = F 1 ∘ rescale a from funext fun q => by simp [halved]] at h1
  have h2 := (hF (rescale a p)).hasFDerivAt.comp p (hasFDerivAt_rescale a p)
  exact congrArg (fun L : SpaceTime →L[ℝ] SpaceTime => L u) (h1.unique h2)

/-- Isotopic lower factors give isotopic stacks. -/
theorem IsIsotopicRelCollars.stack_left {S S' : LinkCobordism L₀ L₁} {T : LinkCobordism L₁ L₂}
    (h : S.IsIsotopicRelCollars S') (hS : S.IsCollared) (hS' : S'.IsCollared)
    (hT : T.IsCollared) :
    (stack S T hS hT).IsIsotopicRelCollars (stack S' T hS' hT) := by
  obtain ⟨F, hF, hG, h0, ⟨ε, hε, hfix⟩, himg, hpos⟩ := h
  have hid : ∀ p : SpaceTime, (1 - ε) / 2 < p.2 → halved 0 F 1 p = p := fun p hp =>
    halved_eq_self hfix fun hm => by linarith [hm.2]
  have hup : ∀ p, rescale 1 p ∈ T.carrier → halved 0 F 1 p = p := fun p hp =>
    hid p (by linarith [(time_upper hp).1])
  have hlow : ∀ p, rescale 0 p ∈ S.carrier → rescale 0 (halved 0 F 1 p) ∈ S'.carrier :=
    fun p hp => by
      rw [← himg]
      exact ⟨rescale 0 p, hp, by simp [halved]⟩
  refine ⟨halved 0 F, contDiff_halved hF, contDiff_halved_symm hG, ?_,
    ⟨ε / 2, half_pos hε, fun s p hp => halved_eq_self hfix fun hm => hp ?_⟩, ?_, fun p u v h => ?_⟩
  · ext p <;> simp [halved, h0]
  · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · show halved 0 F 1 '' stackCarrier S T = stackCarrier S' T
    rw [stackCarrier, stackCarrier, image_union]
    congr 1
    · rw [← himg, ← image_comp, ← image_comp]
      exact image_congr fun q _ => by simp [halved]
    · rw [← image_comp]
      refine image_congr fun q hq => ?_
      exact hup _ (by simpa using hq)
  · rcases h with h | h
    · have hp := mem_carrier_of_isPositiveFrame S h
      show stackPositive S' T _ _ _
      rw [stackPositive_lower hS' hT (hlow p hp),
        stretch_fderiv_halved ((contDiff_apply_one hF).differentiable (by simp)),
        stretch_fderiv_halved ((contDiff_apply_one hF).differentiable (by simp))]
      simpa [halved] using hpos _ _ _ h
    · have hp := mem_carrier_of_isPositiveFrame T h
      have hev : (halved 0 F 1 : SpaceTime → SpaceTime) =ᶠ[𝓝 p] id :=
        eventually_of_mem ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (show (1 - ε) / 2 < p.2 by linarith [(time_upper hp).1])) hid
      rw [hev.fderiv_eq, fderiv_id, hup p hp]
      exact Or.inr h

/-- Isotopic upper factors give isotopic stacks. -/
theorem IsIsotopicRelCollars.stack_right {S : LinkCobordism L₀ L₁} {T T' : LinkCobordism L₁ L₂}
    (h : T.IsIsotopicRelCollars T') (hS : S.IsCollared) (hT : T.IsCollared)
    (hT' : T'.IsCollared) :
    (stack S T hS hT).IsIsotopicRelCollars (stack S T' hS hT') := by
  obtain ⟨F, hF, hG, h0, ⟨ε, hε, hfix⟩, himg, hpos⟩ := h
  have hid : ∀ p : SpaceTime, p.2 < (1 + ε) / 2 → halved 1 F 1 p = p := fun p hp =>
    halved_eq_self hfix fun hm => by linarith [hm.1]
  have hlow : ∀ p, rescale 0 p ∈ S.carrier → halved 1 F 1 p = p := fun p hp =>
    hid p (by linarith [(time_lower hp).2])
  have hup : ∀ p, rescale 1 p ∈ T.carrier → rescale 1 (halved 1 F 1 p) ∈ T'.carrier :=
    fun p hp => by
      rw [← himg]
      exact ⟨rescale 1 p, hp, by simp [halved]⟩
  refine ⟨halved 1 F, contDiff_halved hF, contDiff_halved_symm hG, ?_,
    ⟨ε / 2, half_pos hε, fun s p hp => halved_eq_self hfix fun hm => hp ?_⟩, ?_, fun p u v h => ?_⟩
  · ext p <;> simp [halved, h0]
  · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · show halved 1 F 1 '' stackCarrier S T = stackCarrier S T'
    rw [stackCarrier, stackCarrier, image_union]
    congr 1
    · rw [← image_comp]
      refine image_congr fun q hq => ?_
      exact hlow _ (by simpa using hq)
    · rw [← himg, ← image_comp, ← image_comp]
      exact image_congr fun q _ => by simp [halved]
  · rcases h with h | h
    · have hp := mem_carrier_of_isPositiveFrame S h
      have hev : (halved 1 F 1 : SpaceTime → SpaceTime) =ᶠ[𝓝 p] id :=
        eventually_of_mem ((isOpen_lt continuous_snd continuous_const).mem_nhds
          (show p.2 < (1 + ε) / 2 by linarith [(time_lower hp).2])) hid
      rw [hev.fderiv_eq, fderiv_id, hlow p hp]
      exact Or.inl h
    · have hp := mem_carrier_of_isPositiveFrame T h
      show stackPositive S T' _ _ _
      rw [stackPositive_upper hS hT' (hup p hp),
        stretch_fderiv_halved ((contDiff_apply_one hF).differentiable (by simp)),
        stretch_fderiv_halved ((contDiff_apply_one hF).differentiable (by simp))]
      simpa [halved] using hpos _ _ _ h

/-! ### Changes of time -/

/-- Two cobordisms that correspond under a change of time are isotopic: at each time either both
are one product or the change carries the one oriented slice to the other. -/
theorem isIsotopicRelCollars_retime (S T : LinkCobordism L₀ L₁) (h : TimeChange)
    (H : ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ L, S.IsProductAt L t ∧ T.IsProductAt L (h.toFun t)) ∨
      ((∀ x, (x, t) ∈ S.carrier ↔ (x, h.toFun t) ∈ T.carrier) ∧
        ∀ x u v, S.IsPositiveFrame (x, t) u v → T.IsPositiveFrame (x, h.toFun t)
          (u.1, deriv h.toFun t * u.2) (v.1, deriv h.toFun t * v.2))) :
    S.IsIsotopicRelCollars T := by
  let F : ℝ → SpaceTime ≃ SpaceTime := fun s => (Equiv.refl _).prodCongr (h.interp s)
  have happ : ∀ p : SpaceTime, F 1 p = (p.1, h.toFun p.2) := fun p =>
    Prod.ext rfl (h.interp_one p.2)
  have hmem : ∀ p : SpaceTime, p ∈ S.carrier ↔ F 1 p ∈ T.carrier := fun p => by
    rw [happ]
    by_cases ht : p.2 ∈ Icc (0 : ℝ) 1
    · rcases H p.2 ht with ⟨L, hS, hT⟩ | ⟨hm, -⟩
      · exact (hS.mem_iff p.1).trans (hT.mem_iff p.1).symm
      · exact hm p.1
    · exact iff_of_false (fun hp => ht (S.mem_slab p hp))
        fun hp => ht ((h.mem_Icc_iff _).1 (T.mem_slab _ hp))
  have hd : ∀ p : SpaceTime, HasFDerivAt (F 1)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).prod
        (deriv h.toFun p.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p := fun p =>
    (hasFDerivAt_fst.prodMk ((h.hasDerivAt p.2).comp_hasFDerivAt p hasFDerivAt_snd))
      |>.congr_of_eventuallyEq (Eventually.of_forall happ)
  refine ⟨F, ?_, ?_, ?_, ⟨h.margin, h.margin_pos, fun s p hp => Prod.ext rfl ?_⟩, ?_,
    fun p u v hpos => ?_⟩
  · exact (contDiff_fst.comp contDiff_snd).prodMk
      (h.contDiff_interp.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  · exact (contDiff_fst.comp contDiff_snd).prodMk
      (h.contDiff_interp_symm.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  · ext p <;> simp [F, h.interp_zero]
  · exact h.mix_eq_self hp s
  · ext q
    rw [mem_image_equiv, hmem, Equiv.apply_symm_apply]
  · have hp := mem_carrier_of_isPositiveFrame S hpos
    have ht := S.mem_slab p hp
    have hev : ∀ w, fderiv ℝ (F 1) p w = (w.1, deriv h.toFun p.2 * w.2) := fun w => by
      rw [(hd p).fderiv]
      ext <;> simp
    rw [hev, hev, happ]
    rcases H p.2 ht with ⟨L, hS, hT⟩ | ⟨-, hfr⟩
    · obtain ⟨hx, hu, hv, hf⟩ := (hS.pos_iff p.1 u v).1 hpos
      rw [hT.pos_iff]
      refine ⟨hx, ?_, ?_, ?_⟩
      · exact (hT.mem_span_iff _ hx _).2 ((hS.mem_span_iff _ hx u).1 hu)
      · exact (hT.mem_span_iff _ hx _).2 ((hS.mem_span_iff _ hx v).1 hv)
      · have he : form L (p.1, h.toFun p.2) (u.1, deriv h.toFun p.2 * u.2)
            (v.1, deriv h.toFun p.2 * v.2) = deriv h.toFun p.2 * form L (p.1, p.2) u v := by
          simp only [form_apply]
          ring
        rw [he]
        exact mul_pos (h.deriv_pos _) hf
    · exact hfr p.1 u v hpos

/-- The product is a collared cobordism. -/
theorem isCollared_product (L : Link) : (product L).IsCollared :=
  ⟨1 / 2, by norm_num, fun x t => ⟨fun ht => ⟨And.left, fun hx => ⟨hx, ht.1, by linarith [ht.2]⟩⟩,
    fun ht => ⟨And.left, fun hx => ⟨hx, by linarith [ht.1], ht.2⟩⟩⟩⟩

/-- The product is the product at every time. -/
theorem isProductAt_product (L : Link) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (product L).IsProductAt L t :=
  (product L).isProductAt_of_open isOpen_univ isPreconnected_Icc (fun _ hr => ⟨trivial, hr⟩)
    (fun _ _ hr => ⟨And.left, fun hx => ⟨hx, hr.2⟩⟩) (t₀ := 0) ⟨le_rfl, zero_le_one⟩
    (product L).slice_zero ht

section Stack

variable {S : LinkCobordism L₀ L₁} {T : LinkCobordism L₁ L₂} (hS : S.IsCollared)
  (hT : T.IsCollared)

/-- A product in the lower factor is one in the stack. -/
theorem IsProductAt.stack_lower {L : Link} {t : ℝ} (h : S.IsProductAt L (2 * t))
    (ht : t ≤ 1 / 2) : (stack S T hS hT).IsProductAt L t := by
  have hr : ∀ x, rescale 0 (x, t) = (x, 2 * t) := fun x => by simp [rescale_apply]
  have hm : ∀ x, (x, t) ∈ stackCarrier S T ↔ x ∈ L.image := fun x => by
    rw [mem_stackCarrier, hr, h.mem_iff, or_iff_left_iff_imp]
    intro hx
    have := (time_upper hx).1
    obtain rfl : t = 1 / 2 := le_antisymm ht this
    have h1 : (x, (0 : ℝ)) ∈ T.carrier := by simpa [rescale_apply] using hx
    have h2 : (x, (1 : ℝ)) ∈ S.carrier := S.slice_one.1.superset (T.slice_zero.1.subset h1)
    rwa [show (1 : ℝ) = 2 * (1 / 2) by norm_num, h.mem_iff] at h2
  refine ⟨hm, fun x hx u => ?_, fun x u v => ?_⟩
  · refine (mem_tangentSpan_lower hS hT (by rw [hr]; exact (h.mem_iff x).2 hx)).trans ?_
    rw [hr, h.mem_span_iff x hx, stretch_apply]
  · by_cases hx : x ∈ L.image
    · have hp : rescale 0 (x, t) ∈ S.carrier := by rw [hr]; exact (h.mem_iff x).2 hx
      refine (stackPositive_lower hS hT hp u v).trans ?_
      show _ ↔ x ∈ L.image ∧ u ∈ tangentSpan (stackCarrier S T) (x, t) ∧
        v ∈ tangentSpan (stackCarrier S T) (x, t) ∧ _
      rw [hr, h.pos_iff, mem_tangentSpan_lower hS hT hp, mem_tangentSpan_lower hS hT hp, hr,
        form_stretch L (x, t) (x, 2 * t) u v rfl]
      simp only [Nat.ofNat_pos, mul_pos_iff_of_pos_left]
    · exact iff_of_false (fun hf => hx ((hm x).1 (mem_carrier_of_isPositiveFrame _ hf)))
        fun hf => hx hf.1

/-- A product in the upper factor is one in the stack. -/
theorem IsProductAt.stack_upper {L : Link} {t : ℝ} (h : T.IsProductAt L (2 * t - 1))
    (ht : 1 / 2 ≤ t) : (stack S T hS hT).IsProductAt L t := by
  have hr : ∀ x, rescale 1 (x, t) = (x, 2 * t - 1) := fun x => by simp [rescale_apply]
  have hm : ∀ x, (x, t) ∈ stackCarrier S T ↔ x ∈ L.image := fun x => by
    rw [mem_stackCarrier, hr, h.mem_iff, or_iff_right_iff_imp]
    intro hx
    have := (time_lower hx).2
    obtain rfl : t = 1 / 2 := le_antisymm this ht
    have h1 : (x, (1 : ℝ)) ∈ S.carrier := by simpa [rescale_apply] using hx
    have h2 : (x, (0 : ℝ)) ∈ T.carrier := T.slice_zero.1.superset (S.slice_one.1.subset h1)
    rwa [show (0 : ℝ) = 2 * (1 / 2) - 1 by norm_num, h.mem_iff] at h2
  refine ⟨hm, fun x hx u => ?_, fun x u v => ?_⟩
  · refine (mem_tangentSpan_upper hS hT (by rw [hr]; exact (h.mem_iff x).2 hx)).trans ?_
    rw [hr, h.mem_span_iff x hx, stretch_apply]
  · by_cases hx : x ∈ L.image
    · have hp : rescale 1 (x, t) ∈ T.carrier := by rw [hr]; exact (h.mem_iff x).2 hx
      refine (stackPositive_upper hS hT hp u v).trans ?_
      show _ ↔ x ∈ L.image ∧ u ∈ tangentSpan (stackCarrier S T) (x, t) ∧
        v ∈ tangentSpan (stackCarrier S T) (x, t) ∧ _
      rw [hr, h.pos_iff, mem_tangentSpan_upper hS hT hp, mem_tangentSpan_upper hS hT hp, hr,
        form_stretch L (x, t) (x, 2 * t - 1) u v rfl]
      simp only [Nat.ofNat_pos, mul_pos_iff_of_pos_left]
    · exact iff_of_false (fun hf => hx ((hm x).1 (mem_carrier_of_isPositiveFrame _ hf)))
        fun hf => hx hf.1

/-- In the open lower half the stack is the lower factor. -/
theorem mem_stack_lower {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : t < 1 / 2) :
    (x, t) ∈ (stack S T hS hT).carrier ↔ (x, 2 * t) ∈ S.carrier := by
  show (x, t) ∈ stackCarrier S T ↔ _
  rw [mem_stackCarrier, or_iff_left fun h => by
    have := (time_upper h).1; dsimp at this; linarith]
  simp [rescale_apply]

/-- In the open upper half the stack is the upper factor. -/
theorem mem_stack_upper {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : 1 / 2 < t) :
    (x, t) ∈ (stack S T hS hT).carrier ↔ (x, 2 * t - 1) ∈ T.carrier := by
  show (x, t) ∈ stackCarrier S T ↔ _
  rw [mem_stackCarrier, or_iff_right fun h => by
    have := (time_lower h).2; dsimp at this; linarith]
  simp [rescale_apply]

/-- In the open lower half the orientation is that of the lower factor. -/
theorem pos_stack_lower {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : t < 1 / 2) {u v : SpaceTime} :
    (stack S T hS hT).IsPositiveFrame (x, t) u v ↔
      S.IsPositiveFrame (x, 2 * t) (u.1, 2 * u.2) (v.1, 2 * v.2) := by
  show stackPositive S T _ _ _ ↔ _
  rw [stackPositive, or_iff_left fun h => by
    have := (time_upper (mem_carrier_of_isPositiveFrame T h)).1; dsimp at this; linarith]
  simp [rescale_apply, stretch_apply]

/-- In the open upper half the orientation is that of the upper factor. -/
theorem pos_stack_upper {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : 1 / 2 < t) {u v : SpaceTime} :
    (stack S T hS hT).IsPositiveFrame (x, t) u v ↔
      T.IsPositiveFrame (x, 2 * t - 1) (u.1, 2 * u.2) (v.1, 2 * v.2) := by
  show stackPositive S T _ _ _ ↔ _
  rw [stackPositive, or_iff_right fun h => by
    have := (time_lower (mem_carrier_of_isPositiveFrame S h)).2; dsimp at this; linarith]
  simp [rescale_apply, stretch_apply]

end Stack

end Canon.LinkCobordism
