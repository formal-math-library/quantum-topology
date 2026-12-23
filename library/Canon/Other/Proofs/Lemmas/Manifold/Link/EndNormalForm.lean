import Canon.Other.Proofs.Lemmas.Manifold.ArcEndStraightening

/-!
# A family of links with arcs that rests near the ends

Inside any neighbourhood of the end points of the arcs a smooth family of links can be deformed,
the end points fixed, to a family that does not move near the ends.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- The parameter of an arc counted from one of its ends, the last one for `true`. -/
private def endParam (e : Bool) (t : ℝ) : ℝ := if e then 1 - t else t

private lemma endParam_endParam (e : Bool) (t : ℝ) : endParam e (endParam e t) = t := by
  cases e <;> simp [endParam]

private lemma endParam_mem_Icc {e : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    endParam e t ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [endParam, ht.1, ht.2]

private lemma contDiff_endParam (e : Bool) : ContDiff ℝ ∞ (endParam e) := by
  cases e <;> unfold endParam <;> simp <;> fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a reversed arc is the reversed velocity. -/
private lemma mfderivWithin_comp_endParam {γ : ℝ → M} {e : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) J γ (Icc 0 1) (endParam e t)) :
    (mfderivWithin 𝓘(ℝ) J (fun t => γ (endParam e t)) (Icc 0 1) t (1 : ℝ) : E) =
      (if e then (-1 : ℝ) else 1) •
        (mfderivWithin 𝓘(ℝ) J γ (Icc 0 1) (endParam e t) (1 : ℝ) : E) := by
  have hd : HasDerivWithinAt (endParam e) (if e then (-1 : ℝ) else 1) (Icc 0 1) t := by
    cases e
    · exact hasDerivWithinAt_id t _
    · exact (hasDerivWithinAt_id t _).const_sub 1
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) t ht
  rw [show (fun t => γ (endParam e t)) = γ ∘ endParam e from rfl,
    mfderivWithin_comp t hγ hd.differentiableWithinAt.mdifferentiableWithinAt
      (fun r hr => endParam_mem_Icc hr)
      ((uniqueDiffOn_Icc (zero_lt_one (α := ℝ))).uniqueMDiffOn t ht)]
  show (mfderivWithin 𝓘(ℝ) J γ (Icc 0 1) (endParam e t))
    (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (endParam e) (Icc 0 1) t (1 : ℝ)) = _
  rw [mfderivWithin_eq_fderivWithin]
  show (mfderivWithin 𝓘(ℝ) J γ (Icc 0 1) (endParam e t))
    (fderivWithin ℝ (endParam e) (Icc 0 1) t 1) = _
  rw [fderivWithin_derivWithin, hd.derivWithin hu]
  cases e
  · simp
  · exact (map_neg (mfderivWithin 𝓘(ℝ) J γ (Icc 0 1) (endParam true t)) (1 : ℝ)).trans
      (neg_one_smul ℝ _).symm

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- A vector and its opposite are tangent to a set together. -/
lemma neg_mem_tangentConeAt_real {s : Set E} {x v : E} (h : v ∈ tangentConeAt ℝ s x) :
    -v ∈ tangentConeAt ℝ s x := by
  obtain ⟨α, L, hL, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt h
  exact mem_tangentConeAt_of_seq L (fun n => -c n) d hd₀ hds
    (by simpa only [neg_smul] using hcd.neg)

/-- A signed vector is tangent to the boundary only if the vector is. -/
lemma isTangentToBoundary_sign {x : M} {v : E} {e : Bool}
    (h : IsTangentToBoundary J x ((if e then (-1 : ℝ) else 1) • v)) :
    IsTangentToBoundary J x v := by
  cases e
  · simpa [IsTangentToBoundary] using h
  · exact neg_neg v ▸ neg_mem_tangentConeAt_real (by simpa [IsTangentToBoundary] using h)

variable [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {Φ : Fin c → ℝ × ℝ → M} {Ψ : Fin a → ℝ × ℝ → M}

/-- A smooth family of links with fixed end points is deformed, in any open set about the end
points, to one that rests near the ends. The circles are not moved. -/
theorem exists_stationary_family (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (Φ i))
    (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (Ψ i) (univ ×ˢ Icc 0 1))
    (hfam : ∀ u, IsProperLinkFamily J (fun i t => Φ i (u, t)) fun i t => Ψ i (u, t))
    (hend : ∀ i u, Ψ i (u, 0) = Ψ i (0, 0) ∧ Ψ i (u, 1) = Ψ i (0, 1))
    {W : Set M} (hW : IsOpen W) (hW0 : ∀ i, Ψ i (0, 0) ∈ W ∧ Ψ i (0, 1) ∈ W) :
    ∃ δ > 0, ∃ G : Fin a → ℝ × ℝ × ℝ → M,
      (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (G i) (univ ×ˢ (univ ×ˢ Icc 0 1))) ∧
      (∀ s u, IsProperLinkFamily J (fun i t => Φ i (Real.smoothTransition u, t))
        fun i t => G i (s, u, t)) ∧
      (∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, G i (0, u, t) = Ψ i (Real.smoothTransition u, t)) ∧
      (∀ i s u, G i (s, u, 0) = Ψ i (0, 0) ∧ G i (s, u, 1) = Ψ i (0, 1)) ∧
      (∀ i s u, ∀ t ∈ Icc (0 : ℝ) 1, G i (s, u, t) = Ψ i (Real.smoothTransition u, t) ∨
        (G i (s, u, t) ∈ W ∧ Ψ i (Real.smoothTransition u, t) ∈ W)) ∧
      ∀ i u v, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo δ (1 - δ) → G i (1, u, t) = G i (1, v, t) := by
  classical
  set σ : ℝ → ℝ := Real.smoothTransition with hσdef
  set p : Fin a × Bool → M := fun q => Ψ q.1 (0, endParam q.2 0)
  have hendp : ∀ i e u, Ψ i (u, endParam e 0) = p (i, e) := fun i e u => by
    cases e <;> simp [p, endParam, (hend i u).1, (hend i u).2]
  have he01 : ∀ e, endParam e 0 = 0 ∨ endParam e 0 = 1 := fun e => by cases e <;> simp [endParam]
  have heI : ∀ e, endParam e 0 ∈ Icc (0 : ℝ) 1 := fun e => endParam_mem_Icc (by simp)
  have hpb : ∀ q, J.IsBoundaryPoint (p q) := fun q =>
    ((hfam 0).toIsProperImmersionFamily.2.2.2.2.2.2.1 q.1 _ (heI q.2)).2 (he01 q.2)
  have hrs : ∀ e, ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, endParam e q.2) := fun e =>
    contDiff_fst.prodMk ((contDiff_endParam e).comp contDiff_snd)
  have hΨr : ∀ i e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun q => Ψ i (q.1, endParam e q.2))
      (univ ×ˢ Icc 0 1) := fun i e => (hΨ i).comp (hrs e).contMDiff.contMDiffOn
    fun q hq => ⟨mem_univ _, endParam_mem_Icc hq.2⟩
  -- straighten each end
  have hstart := fun q : Fin a × Bool =>
    exists_arc_start_straightening (hΨr q.1 q.2) (fun u => hendp q.1 q.2 u) (hpb q)
      (fun u t ht => by
        rw [J.isInteriorPoint_iff_not_isBoundaryPoint]
        intro hb
        rcases ((hfam u).toIsProperImmersionFamily.2.2.2.2.2.2.1 q.1 _
          (endParam_mem_Icc (Ioo_subset_Icc_self ht))).1 hb with h | h <;>
          cases hq : q.2 <;> simp [endParam, hq] at h <;> linarith [ht.1, ht.2])
      (fun u h => by
        refine (hfam u).toIsProperImmersionFamily.2.2.2.2.2.2.2 q.1 (endParam q.2 0)
          (by rcases he01 q.2 with h | h <;> simp [h]) ?_
        show IsTangentToBoundary J (Ψ q.1 (u, endParam q.2 0)) _
        rw [hendp q.1 q.2 u]
        rw [mfderivWithin_comp_endParam (γ := fun t => Ψ q.1 (u, t)) (by simp)
          ((((hΨ q.1).comp (contDiff_prodMk_right u).contMDiff.contMDiffOn
            fun t ht => ⟨mem_univ _, ht⟩) _ (heI q.2)).mdifferentiableWithinAt (by simp))] at h
        exact isTangentToBoundary_sign h)
  choose η₁ hη₁ hV using hstart
  -- the neighbourhoods
  set K : Fin a × Bool → Set M := fun q => (⋃ j, Φ j '' (Icc 0 1 ×ˢ Icc 0 1)) ∪
    ⋃ j, Ψ j '' (Icc 0 1 ×ˢ {t | t ∈ Icc 0 1 ∧ (j = q.1 → η₁ q ≤ endParam q.2 t)})
  have hKc : ∀ q, IsClosed (K q) := fun q => by
    refine (((isCompact_iUnion fun j => (isCompact_Icc.prod isCompact_Icc).image
      (hΦ j).continuous).union (isCompact_iUnion fun j => ?_))).isClosed
    refine (isCompact_Icc.prod ?_).image_of_continuousOn
      ((hΨ j).continuousOn.mono fun r hr => ⟨mem_univ _, hr.2.1⟩)
    refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1
    by_cases hj : j = q.1
    · simp only [hj, forall_true_left]
      exact isClosed_Icc.inter (isClosed_le continuous_const (contDiff_endParam q.2).continuous)
    · simp only [hj, false_implies, and_true]
      exact isClosed_Icc
  have hpK : ∀ q, p q ∉ K q := by
    rintro ⟨i, e⟩ (h | h) <;> obtain ⟨j, ⟨v, t⟩, ht, he⟩ := mem_iUnion.1 h <;>
      rw [← hendp i e v] at he
    · exact (hfam v).disjoint j i t _ (heI e) he
    · obtain ⟨rfl, rfl⟩ := (hfam v).arc_injective j i t ht.2.1 _ (heI e) he
      linarith [ht.2.2 rfl, endParam_endParam e 0, (hη₁ (j, e)).1]
  have hpinj : Injective p := by
    rintro ⟨i, e⟩ ⟨j, e'⟩ h
    obtain ⟨rfl, h'⟩ := (hfam 0).arc_injective i j _ (heI e) _ (heI e') h
    cases e <;> cases e' <;> simp [endParam] at h' <;> rfl
  obtain ⟨U, hU, hUd⟩ := (finite_range p).t2_separation
  choose η hη F hFs hF0 hFf hFp hFstat hFV hFint hFvel hFnt hFinj using fun q =>
    hV q (U (p q) ∩ W ∩ (K q)ᶜ) (((hU _).2.inter hW).inter (hKc q).isOpen_compl |>.mem_nhds
      ⟨⟨(hU _).1, by rcases q with ⟨i, _ | _⟩; exacts [(hW0 i).1, (by
        simpa [p, endParam] using (hW0 i).2)]⟩, hpK q⟩)
  have hη2 : ∀ q, η q < 1 / 2 := fun q => (hη q).2.trans_lt (hη₁ q).2
  have hsame : ∀ q q' x, x ∈ U (p q) → x ∈ U (p q') → q = q' := fun q q' x h h' => by
    by_contra hne
    exact (hUd (mem_range_self q) (mem_range_self q') (hpinj.ne hne)).le_bot ⟨h, h'⟩
  set G : Fin a → ℝ × ℝ × ℝ → M := fun i r =>
    if r.2.2 ≤ 1 / 2 then F (i, false) r.1 r.2 else F (i, true) r.1 (r.2.1, 1 - r.2.2) with hG
  have hGend : ∀ i e s u t, endParam e t < 1 / 2 →
      G i (s, u, t) = F (i, e) s (u, endParam e t) := fun i e s u t h => by
    cases e <;> simp only [endParam, Bool.false_eq_true, if_false, if_true] at h ⊢
    · exact if_pos h.le
    · exact if_neg (show ¬t ≤ (1 : ℝ) / 2 by linarith)
  have hGmid : ∀ i s u t, (∀ e, η (i, e) ≤ endParam e t) → G i (s, u, t) = Ψ i (σ u, t) :=
    fun i s u t h => by
    simp only [hG]
    split_ifs with h2
    · simpa [endParam] using hFf (i, false) s u t (by simpa [endParam] using h false)
    · simpa [endParam] using hFf (i, true) s u (1 - t) (by simpa [endParam] using h true)
  have hcase : ∀ i t, (∃ e, endParam e t ≤ η (i, e)) ∨ ∀ e, η (i, e) < endParam e t :=
    fun i t => (em _).imp id fun h e => lt_of_not_ge fun he => h ⟨e, he⟩
  -- smoothness
  have hGs : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (G i) (univ ×ˢ (univ ×ˢ Icc 0 1)) := by
    rintro i ⟨s, u, t⟩ hr
    rcases hcase i t with ⟨e, he⟩ | he
    · have hnb : {r : ℝ × ℝ × ℝ | endParam e r.2.2 < 1 / 2} ∈ 𝓝 ((s, u, t) : ℝ × ℝ × ℝ) :=
        (isOpen_lt ((contDiff_endParam e).continuous.comp (by fun_prop)) continuous_const).mem_nhds
          (he.trans_lt (hη2 _))
      refine (((hFs (i, e)).comp (f := fun r : ℝ × ℝ × ℝ => (r.1, r.2.1, endParam e r.2.2))
        (contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((contDiff_endParam e).comp
          contDiff_snd.snd))).contMDiff.contMDiffOn
        fun r hr => ⟨mem_univ _, mem_univ _, endParam_mem_Icc hr.2.2⟩) _
        hr).congr_of_eventuallyEq_of_mem ?_ hr
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnb] with r h
      exact hGend i e r.1 r.2.1 r.2.2 h
    · have hnb : {r : ℝ × ℝ × ℝ | ∀ e, η (i, e) < endParam e r.2.2} ∈
          𝓝 ((s, u, t) : ℝ × ℝ × ℝ) := by
        have hop : IsOpen {r : ℝ × ℝ × ℝ | ∀ e, η (i, e) < endParam e r.2.2} := by
          simp only [ofPred_forall]
          exact isOpen_iInter_of_finite fun e => isOpen_lt continuous_const
            ((contDiff_endParam e).continuous.comp (by fun_prop))
        exact hop.mem_nhds he
      refine (((hΨ i).comp (f := fun r : ℝ × ℝ × ℝ => (σ r.2.1, r.2.2))
        ((Real.smoothTransition.contDiff.comp contDiff_snd.fst).prodMk
          contDiff_snd.snd).contMDiff.contMDiffOn fun r hr => ⟨mem_univ _, hr.2.2⟩) _
        hr).congr_of_eventuallyEq_of_mem ?_ hr
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnb] with r h
      exact hGmid i r.1 r.2.1 r.2.2 fun e => (h e).le
  -- where the points are
  have hpos : ∀ i e s u t, t ∈ Icc (0 : ℝ) 1 → endParam e t ≤ η (i, e) →
      G i (s, u, t) ∈ U (p (i, e)) ∩ W ∩ (K (i, e))ᶜ := fun i e s u t ht he => by
    rw [hGend i e s u t (he.trans_lt (hη2 _))]
    exact hFV (i, e) s u _ ⟨(endParam_mem_Icc ht).1, he⟩
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hnotK : ∀ j e i u t, t ∈ Icc (0 : ℝ) 1 → Ψ j (σ u, t) ∉ K (i, e) →
      j = i ∧ endParam e t < η₁ (i, e) := fun j e i u t ht h => by
    by_contra hcon
    refine h (Or.inr (mem_iUnion.2 ⟨j, (σ u, t), ⟨hσI u, ht, fun hj => ?_⟩, rfl⟩))
    by_contra h'
    exact hcon ⟨hj, not_le.1 h'⟩
  have hGE : ∀ i e s u, G i (s, u, endParam e 0) = p (i, e) := fun i e s u => by
    rw [hGend i e s u _ (by rw [endParam_endParam]; norm_num), endParam_endParam]
    exact hFp (i, e) s u
  have hvelI : ∀ i e s u, ∀ t ∈ Icc (0 : ℝ) 1, endParam e t ≤ η (i, e) →
      (mfderivWithin 𝓘(ℝ) J (fun t => G i (s, u, t)) (Icc 0 1) t (1 : ℝ) : E) =
        (if e then (-1 : ℝ) else 1) •
          (mfderivWithin 𝓘(ℝ) J (fun t => F (i, e) s (u, t)) (Icc 0 1) (endParam e t) (1 : ℝ) : E) :=
    fun i e s u t ht he => by
    have hev : (fun t => G i (s, u, t)) =ᶠ[𝓝[Icc 0 1] t]
        fun t => F (i, e) s (u, endParam e t) :=
      mem_nhdsWithin_of_mem_nhds (((contDiff_endParam e).continuous.continuousAt.eventually
        (gt_mem_nhds (he.trans_lt (hη2 _)))).mono fun r hr => hGend i e s u r hr)
    rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin ht)]
    exact mfderivWithin_comp_endParam (γ := fun t => F (i, e) s (u, t)) ht
      ((((hFs (i, e)).comp (f := fun t => ((s, u, t) : ℝ × ℝ × ℝ))
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffOn
        fun r hr => ⟨mem_univ _, mem_univ _, hr⟩) _ (endParam_mem_Icc ht)).mdifferentiableWithinAt
          (by simp))
  have hfamG : ∀ s u, IsProperLinkFamily J (fun i t => Φ i (σ u, t)) fun i t => G i (s, u, t) := by
    intro s u
    obtain ⟨⟨hcs, hcp, hcv, hci, has, hav, hab, hat⟩, hinjc, hinja, hdis⟩ := hfam (σ u)
    refine ⟨⟨hcs, hcp, hcv, hci, fun i => ?_, fun i t ht => ?_, fun i t ht => ?_, fun i t ht => ?_⟩,
      hinjc, fun i j x hx y hy h => ?_, fun i j x y hy h => ?_⟩
    · exact (hGs i).comp (f := fun t => ((s, u, t) : ℝ × ℝ × ℝ))
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffOn
        fun t ht => ⟨mem_univ _, mem_univ _, ht⟩
    · rcases hcase i t with ⟨e, he⟩ | he
      · intro h0
        refine hFvel (i, e) s u _ ⟨(endParam_mem_Icc ht).1, he⟩ ?_
        exact (smul_eq_zero.1 ((hvelI i e s u t ht he).symm.trans h0)).resolve_left
          (by cases e <;> simp)
      · have hev : (fun t => G i (s, u, t)) =ᶠ[𝓝[Icc 0 1] t] fun t => Ψ i (σ u, t) :=
          mem_nhdsWithin_of_mem_nhds ((eventually_all.2 fun e =>
            (contDiff_endParam e).continuous.continuousAt.eventually (lt_mem_nhds (he e))).mono
            fun r hr => hGmid i s u r fun e => (hr e).le)
        rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin ht)]
        exact hav i t ht
    · dsimp only
      rcases hcase i t with ⟨e, he⟩ | he
      · rcases (endParam_mem_Icc (e := e) ht).1.eq_or_lt with h0 | h0
        · have ht0 : t = endParam e 0 := by rw [h0, endParam_endParam]
          rw [ht0, hGE]
          exact ⟨fun _ => he01 e, fun _ => hpb _⟩
        · rw [hGend i e s u t (he.trans_lt (hη2 _))]
          refine ⟨fun hb => absurd (hFint (i, e) s u _ ⟨h0, he⟩)
            ((J.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb), fun h => absurd h ?_⟩
          rintro (rfl | rfl) <;> cases e <;> simp [endParam] at h0 he <;>
            linarith [hη2 (i, false), hη2 (i, true)]
      · rw [hGmid i s u t fun e => (he e).le]
        exact hab i t ht
    · obtain ⟨e, rfl⟩ : ∃ e, t = endParam e 0 := by
        rcases ht with rfl | rfl
        exacts [⟨false, by simp [endParam]⟩, ⟨true, by simp [endParam]⟩]
      have he : endParam e (endParam e 0) ≤ η (i, e) := by
        rw [endParam_endParam]; exact (hη (i, e)).1.le
      intro h
      refine hFnt (i, e) s u ?_
      dsimp only at h
      rw [hGE] at h
      have hv := hvelI i e s u _ (heI e) he
      rw [endParam_endParam] at hv
      exact isTangentToBoundary_sign
        ((congrArg (fun v : E => IsTangentToBoundary J (p (i, e)) v) hv).mp h)
    · have key : ∀ i j e, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, endParam e x ≤ η (i, e) →
          (∀ e', η (j, e') < endParam e' y) → G i (s, u, x) = G j (s, u, y) → i = j ∧ x = y := by
        intro i j e x hx y hy he hy' h
        have hm := hpos i e s u x hx he
        rw [h, hGmid j s u y fun e' => (hy' e').le] at hm
        obtain ⟨rfl, hlt⟩ := hnotK j e i u y hy hm.2
        refine ⟨rfl, (endParam_endParam e x).symm.trans (.trans (congrArg _ ?_)
          (endParam_endParam e y))⟩
        refine hFinj (j, e) s u ⟨(endParam_mem_Icc hx).1, he.trans (hη (j, e)).2⟩
          ⟨(endParam_mem_Icc hy).1, hlt.le⟩ ?_
        show F (j, e) s (u, endParam e x) = F (j, e) s (u, endParam e y)
        rw [← hGend j e s u x (he.trans_lt (hη2 _)), h, hGmid j s u y fun e' => (hy' e').le,
          hFf (j, e) s u _ (hy' e).le]
        show _ = Ψ j (σ u, endParam e (endParam e y))
        rw [endParam_endParam]
      rcases hcase i x with ⟨e, he⟩ | hex <;> rcases hcase j y with ⟨e', he'⟩ | hey
      · have hm := hpos i e s u x hx he
        rw [show G i (s, u, x) = G j (s, u, y) from h] at hm
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
          (hsame (i, e) (j, e') _ hm.1.1 (hpos j e' s u y hy he').1.1)
        refine ⟨rfl, (endParam_endParam e x).symm.trans (.trans (congrArg _ ?_)
          (endParam_endParam e y))⟩
        refine hFinj (i, e) s u ⟨(endParam_mem_Icc hx).1, he.trans (hη (i, e)).2⟩
          ⟨(endParam_mem_Icc hy).1, he'.trans (hη (i, e)).2⟩ ?_
        show F (i, e) s (u, endParam e x) = F (i, e) s (u, endParam e y)
        rw [← hGend i e s u x (he.trans_lt (hη2 _)), ← hGend i e s u y (he'.trans_lt (hη2 _))]
        exact h
      · exact key i j e x hx y hy he hey h
      · exact (key j i e' y hy x hx he' hex h.symm).imp Eq.symm Eq.symm
      · rw [hGmid i s u x fun e => (hex e).le, hGmid j s u y fun e => (hey e).le] at h
        exact hinja i j x hx y hy h
    · rcases hcase j y with ⟨e, he⟩ | hey
      · refine (hpos j e s u y hy he).2 (Or.inl (mem_iUnion.2 ⟨i, (σ u, Int.fract x),
          ⟨hσI u, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩))
        rw [← h]
        show Φ i (σ u, x - ⌊x⌋) = _
        simpa using (hcp i).sub_int_mul_eq (x := x) ⌊x⌋
      · rw [hGmid j s u y fun e => (hey e).le] at h
        exact hdis i j x y hy h
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q, δ ≤ η q / 4 := by
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q, δ ≤ η q / 4 := eventually_all.2 fun q =>
      mem_nhdsWithin_of_mem_nhds (eventually_le_nhds (by linarith [(hη q).1]))
    obtain ⟨δ, h, h0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, h0, h⟩
  refine ⟨δ, hδ, G, hGs, hfamG, fun i u t ht => ?_,
    fun i s u => ⟨?_, ?_⟩, fun i s u t ht => ?_, fun i u v t ht hout => ?_⟩
  · rcases hcase i t with ⟨e, he⟩ | he
    · rw [hGend i e 0 u t (he.trans_lt (hη2 _)), hF0 (i, e) u _ (endParam_mem_Icc ht)]
      show Ψ i (σ u, endParam e (endParam e t)) = _
      rw [endParam_endParam]
    · exact hGmid i 0 u t fun e => (he e).le
  · simpa [endParam, p] using hGE i false s u
  · simpa [endParam, p] using hGE i true s u
  · rcases hcase i t with ⟨e, he⟩ | he
    · have hm := hpos i e s u t ht he
      refine Or.inr ⟨hm.1.2, ?_⟩
      have h0 := hFV (i, e) 0 u _ ⟨(endParam_mem_Icc ht).1, he⟩
      rw [hF0 (i, e) u _ (endParam_mem_Icc ht)] at h0
      simpa [endParam_endParam] using h0.1.2
    · exact Or.inl (hGmid i s u t fun e => (he e).le)
  · obtain ⟨e, he⟩ : ∃ e, endParam e t ≤ δ := by
      rcases le_or_gt t δ with h | h
      · exact ⟨false, by simpa [endParam] using h⟩
      · exact ⟨true, by
          simp only [endParam, if_true]
          by_contra h'
          exact hout ⟨h, by linarith⟩⟩
    have hlt : endParam e t < 1 / 2 := by linarith [hδη (i, e), hη2 (i, e), (hη (i, e)).1]
    rw [hGend i e 1 u t hlt, hGend i e 1 v t hlt]
    exact hFstat (i, e) u v _ (he.trans (hδη _))

end Canon
