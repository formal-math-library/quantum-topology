import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBox
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStraightening

/-!
# Bands that share their middle part with a straight band

A band that has, away from the faces, the framed points of a straight band follows it along a
homotopy to another straight band, its parts near the faces staying. So a part near a face can be
changed independently of the rest.

## Main definitions

* `Canon.slabCore`

## Main results

* `Canon.SlabHomotopic.eventually_companion`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m n' m' a l a' l' : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
  {e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m'}

/-- The framed points with levels more than `η` away from both faces. -/
def slabCore (η : ℝ) : Set (E × E) := {x | x.1 2 ∈ Ioo η (1 - η)}

lemma mem_slabFramedPoints {γ W : Fin a ⊕ Fin l → ℝ → E} {x : E × E} :
    x ∈ slabFramedPoints γ W ↔ ∃ c, ∃ t ∈ slabTimes c, (γ c t, W c t) = x := by
  simp [slabFramedPoints]

/-- In a family constant near the ends of the arcs the points near the faces are constant. -/
lemma IsSlabFamily.eventually_constant {F G : Fin a ⊕ Fin l → ℝ × ℝ → E} (h : IsSlabFamily e F G)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hwin : ∀ u i (b : Fin 2) t, |t - ((b : ℕ) : ℝ)| < η₀ →
      F (.inl i) (u, t) = endLine (e (i, b)) (slabEndParam b t) ∧
        G (.inl i) (u, t) = sightVector) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, ∀ t ∈ slabTimes c,
      F c (u, t) 2 ∉ Ioo η (1 - η) ∨ F c (0, t) 2 ∉ Ioo η (1 - η) →
        F c (u, t) = F c (0, t) ∧ G c (u, t) = G c (0, t) := by
  obtain ⟨c₀, hc₀, hfar⟩ := h.exists_faceDistance hη₀
  filter_upwards [Ioo_mem_nhdsGT hc₀] with η hη u hu c t ht hor
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hout : ∀ {z : ℝ}, z ∈ Icc c₀ (1 - c₀) → z ∈ Ioo η (1 - η) := fun {z} hz =>
    ⟨hη.2.trans_le hz.1, by linarith [hz.2, hη.2]⟩
  rcases c with i | i
  · by_cases hb : ∀ b, η₀ ≤ slabEndParam b t
    · exact absurd hor (not_or.2 ⟨not_not.2 (hout ((hfar u hu).1 i t ht hb)),
        not_not.2 (hout ((hfar 0 h01).1 i t ht hb))⟩)
    · push Not at hb
      obtain ⟨b, hb⟩ := hb
      have hb' : |t - ((b : ℕ) : ℝ)| < η₀ := by
        refine lt_of_le_of_lt (le_of_eq ?_) hb
        rw [← abs_of_nonneg (slabEndParam_mem_Icc ht).1, slabEndParam, abs_mul,
          show |endDir b| = 1 by fin_cases b <;> norm_num [endDir], one_mul]
      exact ⟨(hwin u i b t hb').1.trans (hwin 0 i b t hb').1.symm,
        (hwin u i b t hb').2.trans (hwin 0 i b t hb').2.symm⟩
  · exact absurd hor (not_or.2 ⟨not_not.2 (hout ((hfar u hu).2 i t)),
      not_not.2 (hout ((hfar 0 h01).2 i t))⟩)

/-- Away from the faces a curve through the points of a band is read in the parameters of the
band smoothly. -/
lemma IsSlabBand.exists_param {X U : Fin a ⊕ Fin l → ℝ → E} (hX : IsSlabBand e X U)
    {g : Fin a ⊕ Fin l → ℝ → E} (hg : ∀ c, ContDiff ℝ ∞ (g c))
    (hgX : ∀ c, EqOn (g c) (X c) (slabTimes c)) {κ : ℝ → E} {S : Set ℝ} {t₀ : ℝ}
    (hS : UniqueDiffWithinAt ℝ S t₀) (ht₀ : t₀ ∈ S) (hκ : ContDiffWithinAt ℝ ∞ κ S t₀)
    (hκ₀ : derivWithin κ S t₀ ≠ 0) (hmid : κ t₀ 2 ∈ Ioo (0 : ℝ) 1)
    (hsub : ∀ᶠ t in 𝓝[S] t₀, ∃ c, ∃ s ∈ slabTimes c, X c s = κ t) :
    ∃ c, ∃ σ : ℝ → ℝ, ContDiffWithinAt ℝ ∞ σ S t₀ ∧
      derivWithin σ S t₀ ≠ 0 ∧ σ t₀ ∈ slabTimes c ∧
      ∀ᶠ t in 𝓝[S] t₀, σ t ∈ slabTimes c ∧ X c (σ t) = κ t := by
  obtain ⟨c, s₀, hs₀, he₀⟩ := hsub.self_of_nhdsWithin ht₀
  have hd₀ : deriv (g c) s₀ ≠ 0 := fun h0 => hX.deriv_ne_zero c hs₀ (by
    rw [← derivWithin_congr (hgX c) (hgX c hs₀), ((hg c).differentiable (by simp) s₀).derivWithin
      (uniqueDiffOn_slabTimes c s₀ hs₀), h0])
  obtain ⟨U', hU', ψ, hψ, hleft⟩ := exists_local_inverse (hg c) hd₀
  rw [hgX c hs₀, he₀] at hU'
  have htimes : slabTimes c ∈ 𝓝 s₀ := by
    rcases c with i | i
    · refine Icc_mem_nhds ?_ ?_
      · refine lt_of_le_of_ne hs₀.1 fun h0 => ?_
        have := hX.end_height i 0
        simp only [Fin.val_zero, Nat.cast_zero, h0, he₀, tangleBoundaryPoint_two] at this
        rw [this] at hmid
        split_ifs at hmid <;> linarith [hmid.1, hmid.2]
      · refine lt_of_le_of_ne hs₀.2 fun h1 => ?_
        have := hX.end_height i 1
        simp only [Fin.val_one, Nat.cast_one, ← h1, he₀, tangleBoundaryPoint_two] at this
        rw [this] at hmid
        split_ifs at hmid <;> linarith [hmid.1, hmid.2]
    · exact univ_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hleft htimes) (Metric.ball_mem_nhds s₀ one_half_pos))
  classical
  -- the parameters away from `s₀`
  set J : Fin a ⊕ Fin l → Set ℝ := fun c' =>
    if c' = c then
      Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Icc (s₀ - 1 / 2) (s₀ + 1 / 2)) c' ∩
        {t | δ ≤ |t - s₀|}
    else Icc 0 1 with hJ
  set Kf : Set E := ⋃ c', g c' '' J c' with hKf
  have hJc : ∀ c', IsCompact (J c') := fun c' => by
    simp only [hJ]
    split_ifs
    · refine IsCompact.inter_right ?_ (isClosed_le continuous_const (by fun_prop))
      cases c' <;> exact isCompact_Icc
    · exact isCompact_Icc
  have hKc : IsClosed Kf :=
    isClosed_iUnion_of_finite fun c' => ((hJc c').image (hg c').continuous).isClosed
  have hJs : ∀ c', J c' ⊆ slabTimes c' := fun c' => by
    simp only [hJ]
    split_ifs
    · refine inter_subset_left.trans ?_
      cases c' <;> simp [slabTimes]
    · exact Icc_subset_slabTimes c'
  have hnot : κ t₀ ∉ Kf := by
    simp only [hKf, mem_iUnion]
    rintro ⟨c', t, ht, he⟩
    rw [hgX c' (hJs c' ht), ← he₀] at he
    obtain ⟨rfl, h'⟩ := hX.eq_imp c' c t (hJs c' ht) s₀ hs₀ he
    simp only [hJ, if_true] at ht
    rcases h' with rfl | ⟨⟨i, rfl⟩, j, hj⟩
    · simp at ht
      linarith
    · obtain ⟨⟨h1, h2⟩, h3⟩ := ht
      have hj0 : (j : ℝ) = 0 := by
        have : |(j : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> linarith
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      simp only [mem_ofPred_eq, hj, hj0, add_zero, sub_self, abs_zero] at h3
      linarith
  have hcont : ContinuousWithinAt κ S t₀ := hκ.continuousWithinAt
  have hev : ∀ᶠ t in 𝓝[S] t₀,
      ψ (κ t) ∈ slabTimes c ∧ X c (ψ (κ t)) = κ t := by
    filter_upwards [hsub, hcont.tendsto.eventually (hKc.isOpen_compl.mem_nhds hnot)]
      with t ⟨c', s, hs, he⟩ hK
    -- the parameter is brought next to `s₀`
    obtain ⟨s', hs', he', hfund⟩ : ∃ s', s' ∈ slabTimes c' ∧ X c' s' = κ t ∧
        (c' ≠ c → s' ∈ Icc (0 : ℝ) 1) ∧ ((∃ i, c' = .inr i) → c' = c → |s' - s₀| ≤ 1 / 2) := by
      rcases c' with i | i
      · exact ⟨s, hs, he, fun _ => hs, fun ⟨_, hi⟩ => absurd hi (by simp)⟩
      · by_cases hic : (Sum.inr i : Fin a ⊕ Fin l) = c
        · refine ⟨s - round (s - s₀), mem_univ _, ?_, fun h => absurd hic h, fun _ _ => ?_⟩
          · have := (hX.periodic i).sub_int_mul_eq (x := s) (round (s - s₀))
            rw [mul_one] at this
            rw [this, he]
          · simpa [sub_right_comm] using abs_sub_round (s - s₀)
        · refine ⟨Int.fract s, mem_univ _, ?_,
            fun _ => ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, fun _ h => absurd h hic⟩
          have := (hX.periodic i).sub_int_mul_eq (x := s) ⌊s⌋
          rw [mul_one] at this
          rw [← Int.self_sub_floor, this, he]
    have hnJ : s' ∉ J c' := fun hmem => hK (mem_iUnion.2 ⟨c', s', hmem, (hgX c' hs').trans he'⟩)
    have hcc : c' = c := by
      by_contra hne
      simp only [hJ, if_neg hne] at hnJ
      exact hnJ (hfund.1 hne)
    subst hcc
    simp only [hJ, if_true, mem_inter_iff, not_and] at hnJ
    have hlt : |s' - s₀| < δ := by
      refine not_le.1 (hnJ ?_)
      rcases c' with i | i
      · exact hs'
      · have := abs_le.1 (hfund.2 ⟨i, rfl⟩ rfl)
        exact ⟨by linarith, by linarith⟩
    obtain ⟨⟨⟨-, hl⟩, hmem⟩, -⟩ := hball (show s' ∈ Metric.ball s₀ δ by
      rwa [Metric.mem_ball, Real.dist_eq])
    rw [← he', ← hgX _ hs', hl]
    exact ⟨hmem, (hgX _ hs').symm ▸ rfl⟩
  have hψ₀ : ψ (κ t₀) = s₀ := by
    rw [← he₀, ← hgX c hs₀]
    exact (hleft.self_of_nhds).2
  have hσ : ContDiffWithinAt ℝ ∞ (fun t => ψ (κ t)) S t₀ :=
    (hψ.contDiffAt hU').comp_contDiffWithinAt t₀ hκ
  refine ⟨c, _, hσ, fun h0 => hκ₀ ?_, hψ₀.symm ▸ hs₀, hev⟩
  have h1 := ((hg c).differentiable (by simp) (ψ (κ t₀))).hasDerivAt.scomp_hasDerivWithinAt t₀
    (hσ.differentiableWithinAt (by simp)).hasDerivWithinAt
  rw [h0, zero_smul] at h1
  have h2 : HasDerivWithinAt κ 0 S t₀ := by
    refine h1.congr_of_eventuallyEq (hev.mono fun t ht => ?_) ?_
    · simp only [comp_apply, hgX c ht.1, ht.2]
    · simp only [comp_apply, hψ₀, hgX c hs₀, he₀]
  exact h2.derivWithin hS

/-- Along a family, constant near the faces and starting at a band, the points of a second band
that are among those of the first are read in its parameters smoothly. -/
lemma IsSlabBand.exists_readParam {κ V : Fin a' ⊕ Fin l' → ℝ → E} (hκ : IsSlabBand e' κ V)
    {X U : Fin a ⊕ Fin l → ℝ → E} (hX : IsSlabBand e X U) {g : Fin a ⊕ Fin l → ℝ → E}
    (hg : ∀ c, ContDiff ℝ ∞ (g c)) (hgX : ∀ c, EqOn (g c) (X c) (slabTimes c))
    {d : Fin a' ⊕ Fin l'} {t₀ : ℝ} (ht₀ : t₀ ∈ slabTimes d) (hmid : κ d t₀ 2 ∈ Ioo (0 : ℝ) 1)
    (hsub : ∀ᶠ t in 𝓝[slabTimes d] t₀, ∃ c, ∃ s ∈ slabTimes c, X c s = κ d t) :
    ∃ c, ∃ σ : ℝ → ℝ, ContDiffWithinAt ℝ ∞ σ (slabTimes d) t₀ ∧
      derivWithin σ (slabTimes d) t₀ ≠ 0 ∧ σ t₀ ∈ slabTimes c ∧
      ∀ᶠ t in 𝓝[slabTimes d] t₀, σ t ∈ slabTimes c ∧ X c (σ t) = κ d t :=
  hX.exists_param hg hgX (uniqueDiffOn_slabTimes d t₀ ht₀) ht₀ (hκ.smooth d t₀ ht₀)
    (hκ.deriv_ne_zero d ht₀) hmid hsub

/-- **A band follows the straight band with which it shares its middle part.** For all small `η`,
a band with the framed points of `X` at the levels between `η` and `1 - η` is homotopic to one
with the framed points of a homotopic straight band there and with its own points elsewhere. -/
theorem SlabHomotopic.eventually_companion {X U X' U' : Fin a ⊕ Fin l → ℝ → E}
    (hX : IsStraightBand e X U) (hX' : IsStraightBand e X' U')
    (h : SlabHomotopic e (X, U) (X', U')) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ {a' l' n' m' : ℕ} {e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m'}
      {κ V : Fin a' ⊕ Fin l' → ℝ → E}, IsSlabBand e' κ V →
      slabFramedPoints κ V ∩ slabCore η = slabFramedPoints X U ∩ slabCore η →
      ∃ κ' V', IsSlabBand e' κ' V' ∧ SlabHomotopic e' (κ, V) (κ', V') ∧
        slabFramedPoints κ' V' = slabFramedPoints κ V \ slabCore η ∪
          slabFramedPoints X' U' ∩ slabCore η := by
  classical
  obtain ⟨F₀, G₀, hF₀, h₀⟩ := h
  obtain ⟨F, G, hFc, hGc, ⟨η₀, hη₀, hwin⟩, hs, hh⟩ := hF₀.exists_straightened
  have hF0 : ∀ c, ∀ t ∈ slabTimes c, F c (0, t) = X c t ∧ G c (0, t) = U c t := fun c t ht => by
    have := (hh 0 (by simp)).2 (hX.straightNear.congr (fun c t ht => (h₀ c t ht).1.1)
      fun c t ht => (h₀ c t ht).1.2) c t ht
    exact ⟨this.1.trans (h₀ c t ht).1.1, this.2.trans (h₀ c t ht).1.2⟩
  have hF1 : ∀ c, ∀ t ∈ slabTimes c, F c (1, t) = X' c t ∧ G c (1, t) = U' c t := fun c t ht => by
    have := (hh 1 (by simp)).2 (hX'.straightNear.congr (fun c t ht => (h₀ c t ht).2.1)
      fun c t ht => (h₀ c t ht).2.2) c t ht
    exact ⟨this.1.trans (h₀ c t ht).2.1, this.2.trans (h₀ c t ht).2.2⟩
  have hfam : IsSlabFamily e F G :=
    ⟨fun c => (hFc c).contDiffOn, fun c => (hGc c).contDiffOn, fun u => (hs u).toIsSlabBand⟩
  set φ : ℝ → ℝ := Real.smoothTransition
  have hφ : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hφ0 : φ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hφ1 : φ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hz := hfam.eventually_constant hη₀ hwin
  obtain ⟨η₁, hη₁, hη₁'⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and hz).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (η₁ / 2) (1 / 8) from
    lt_min (half_pos hη₁) (by norm_num)), hz] with η hη hzη
  intro a' l' n' m' e' κ V hκ hshare
  obtain ⟨hηη, hη8⟩ := lt_min_iff.1 hη.2
  have hη0 : (0 : ℝ) < η := hη.1
  set M : Set ℝ := Ioo η (1 - η) with hM
  -- the carried point
  let Θ : ℝ → E × E → E × E := fun u x =>
    if h : ∃ p : (Fin a ⊕ Fin l) × ℝ, p.2 ∈ slabTimes p.1 ∧ X p.1 p.2 = x.1 ∧ x.1 2 ∈ M
    then (F h.choose.1 (φ u, h.choose.2), G h.choose.1 (φ u, h.choose.2)) else x
  have hΘ : ∀ u c, ∀ s ∈ slabTimes c, X c s 2 ∈ M → ∀ v,
      Θ u (X c s, v) = (F c (φ u, s), G c (φ u, s)) := by
    intro u c s hs' hz' v
    have hex : ∃ p : (Fin a ⊕ Fin l) × ℝ, p.2 ∈ slabTimes p.1 ∧ X p.1 p.2 = (X c s, v).1 ∧
        (X c s, v).1 2 ∈ M := ⟨(c, s), hs', rfl, hz'⟩
    have key : ∀ p : (Fin a ⊕ Fin l) × ℝ, p.2 ∈ slabTimes p.1 → X p.1 p.2 = X c s →
        (F p.1 (φ u, p.2), G p.1 (φ u, p.2)) = (F c (φ u, s), G c (φ u, s)) := by
      rintro ⟨d, t⟩ hd he
      obtain ⟨rfl, h'⟩ := hX.eq_imp _ _ _ hd _ hs' he
      rcases h' with rfl | ⟨⟨i, rfl⟩, j, rfl⟩
      · rfl
      · have e1 := ((hs (φ u)).periodic i).int_mul j t
        have e2 := ((hs (φ u)).periodic_field i).int_mul j t
        simp only [mul_one] at e1 e2
        rw [e1, e2]
    simp only [Θ, dif_pos hex]
    exact key _ hex.choose_spec.1 hex.choose_spec.2.1
  have hout : ∀ u x, x.1 2 ∉ M → Θ u x = x := fun u x hx =>
    dif_neg fun ⟨_, _, _, h⟩ => hx h
  -- the middle points are those of `X`
  have hread : ∀ d, ∀ t ∈ slabTimes d, κ d t 2 ∈ M →
      ∃ c, ∃ s ∈ slabTimes c, X c s = κ d t ∧ U c s = V d t := fun d t ht hm => by
    have : (κ d t, V d t) ∈ slabFramedPoints X U ∩ slabCore η :=
      hshare ▸ ⟨mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩, hm⟩
    obtain ⟨c, s, hs', he⟩ := mem_slabFramedPoints.1 this.1
    exact ⟨c, s, hs', Prod.ext_iff.1 he⟩
  have hlow : ∀ u d, ∀ t ∈ slabTimes d, κ d t 2 ∉ Ioo (2 * η) (1 - 2 * η) →
      Θ u (κ d t, V d t) = (κ d t, V d t) := by
    intro u d t ht hlw
    by_cases hm : κ d t 2 ∈ M
    · obtain ⟨c, s, hs', he, heU⟩ := hread d t ht hm
      obtain ⟨e0, e1⟩ := hF0 c s hs'
      obtain ⟨h2, h3⟩ := hη₁' (φ u) (hφ u) c s hs' (.inr (by
        rw [e0, he]
        exact fun hmem => hlw ⟨by linarith [hmem.1], by linarith [hmem.2]⟩))
      rw [← he, hΘ u c s hs' (he ▸ hm), h2, h3, e0, e1, heU]
    · exact hout u _ hm
  set B : Fin a' ⊕ Fin l' → ℝ × ℝ → E := fun d p => (Θ p.1 (κ d p.2, V d p.2)).1 with hB
  set C : Fin a' ⊕ Fin l' → ℝ × ℝ → E := fun d p => (Θ p.1 (κ d p.2, V d p.2)).2 with hC
  have hcont : ∀ d, ∀ t₀ ∈ slabTimes d,
      ContinuousWithinAt (fun t => κ d t 2) (slabTimes d) t₀ := fun d t₀ ht₀ =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
      ((hκ.smooth d).continuousOn t₀ ht₀)
  -- near every parameter the band stays or is read in `X`
  have hloc : ∀ d, ∀ t₀ ∈ slabTimes d,
      (∀ᶠ t in 𝓝[slabTimes d] t₀, ∀ u, B d (u, t) = κ d t ∧ C d (u, t) = V d t) ∨
      (κ d t₀ 2 ∈ M ∧ ∃ c, ∃ σ : ℝ → ℝ, ContDiffWithinAt ℝ ∞ σ (slabTimes d) t₀ ∧
        derivWithin σ (slabTimes d) t₀ ≠ 0 ∧ σ t₀ ∈ slabTimes c ∧ X c (σ t₀) = κ d t₀ ∧
        ∀ᶠ t in 𝓝[slabTimes d] t₀, ∀ u,
          B d (u, t) = F c (φ u, σ t) ∧ C d (u, t) = G c (φ u, σ t)) := by
    intro d t₀ ht₀
    by_cases hm : κ d t₀ 2 ∈ M
    · refine .inr ⟨hm, ?_⟩
      obtain ⟨c, σ, hσ, hσd, hσ0, hev⟩ := hκ.exists_readParam hX.toIsSlabBand
        (g := fun c t => F c (0, t)) (fun c => (hFc c).comp (contDiff_const.prodMk contDiff_id))
        (fun c t ht => (hF0 c t ht).1) ht₀ ⟨hη0.trans hm.1, hm.2.trans (by linarith)⟩ (by
          filter_upwards [(hcont d t₀ ht₀).tendsto.eventually (isOpen_Ioo.mem_nhds hm),
            self_mem_nhdsWithin] with t ht ht'
          obtain ⟨c, s, hs', he, -⟩ := hread d t ht' ht
          exact ⟨c, s, hs', he⟩)
      refine ⟨c, σ, hσ, hσd, hσ0, (hev.self_of_nhdsWithin ht₀).2, ?_⟩
      filter_upwards [(hcont d t₀ ht₀).tendsto.eventually (isOpen_Ioo.mem_nhds hm), hev]
        with t ht ⟨hσt, het⟩ u
      simp only [hB, hC]
      rw [← het, hΘ u c (σ t) hσt (het.symm ▸ ht)]
      exact ⟨rfl, rfl⟩
    · refine .inl ?_
      have hopen : IsOpen ({z : ℝ | z < 2 * η} ∪ {z | 1 - 2 * η < z}) :=
        (isOpen_gt' (2 * η)).union (isOpen_lt' (1 - 2 * η))
      have hmem : κ d t₀ 2 ∈ {z : ℝ | z < 2 * η} ∪ {z | 1 - 2 * η < z} := by
        simp only [hM, mem_Ioo, not_and_or, not_lt] at hm
        simp only [mem_union, mem_ofPred_eq]
        rcases hm with h | h
        exacts [.inl (by linarith), .inr (by linarith)]
      filter_upwards [(hcont d t₀ ht₀).tendsto.eventually (hopen.mem_nhds hmem),
        self_mem_nhdsWithin] with t ht ht' u
      have hlw : κ d t 2 ∉ Ioo (2 * η) (1 - 2 * η) := fun hh => by
        rcases ht with (h : κ d t 2 < 2 * η) | (h : 1 - 2 * η < κ d t 2) <;>
          linarith [hh.1, hh.2]
      have := hlow u d t ht' hlw
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hend : ∀ u i (b : Fin 2), ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ),
      B (.inl i) (u, t) = κ (.inl i) t ∧ C (.inl i) (u, t) = V (.inl i) t := fun u i b => by
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    rcases hloc (.inl i) _ hb with h | ⟨hm, -⟩
    · exact h.mono fun t ht => ht u
    · rw [hκ.end_height i b, tangleBoundaryPoint_two] at hm
      split_ifs at hm <;> linarith [hm.1, hm.2]
  have hend₀ : ∀ u i (b : Fin 2), B (.inl i) (u, ((b : ℕ) : ℝ)) = κ (.inl i) ((b : ℕ) : ℝ) ∧
      C (.inl i) (u, ((b : ℕ) : ℝ)) = V (.inl i) ((b : ℕ) : ℝ) := fun u i b =>
    (hend u i b).self_of_nhdsWithin (by fin_cases b <;> simp)
  have hband : ∀ u, IsSlabBand e' (fun d t => B d (u, t)) fun d t => C d (u, t) := by
    intro u
    refine
      { smooth := fun d t₀ ht₀ => ?_
        smooth_field := fun d t₀ ht₀ => ?_
        periodic := fun i t => by simp only [hB, hκ.periodic i t, hκ.periodic_field i t]
        periodic_field := fun i t => by simp only [hC, hκ.periodic i t, hκ.periodic_field i t]
        independent := fun d t₀ ht₀ => ?_
        eq_imp := fun c d s hs' t ht he => ?_
        arc_mem_slab := fun i t ht => ?_
        circle_mem_slab := fun i t => ?_
        end_height := fun i b => by rw [(hend₀ u i b).1]; exact hκ.end_height i b
        bottom_strictMono := fun j k hjk => by
          simp only [(hend₀ u _ _).1]; exact hκ.bottom_strictMono hjk
        top_strictMono := fun j k hjk => by
          simp only [(hend₀ u _ _).1]; exact hκ.top_strictMono hjk
        transverse := fun i b => by
          rw [Filter.EventuallyEq.derivWithin_eq ((hend u i b).mono fun t ht => ht.1)
            (hend₀ u i b).1]
          exact hκ.transverse i b
        end_field := fun i b => by rw [(hend₀ u i b).2]; exact hκ.end_field i b }
    · rcases hloc d t₀ ht₀ with h | ⟨-, c, σ, hσ, -, -, -, h⟩
      · exact (hκ.smooth d t₀ ht₀).congr_of_eventuallyEq (h.mono fun t ht => (ht u).1)
          (h.self_of_nhdsWithin ht₀ u).1
      · exact ((hFc c).contDiffAt.comp_contDiffWithinAt t₀
          (contDiffWithinAt_const.prodMk hσ)).congr_of_eventuallyEq (h.mono fun t ht => (ht u).1)
          (h.self_of_nhdsWithin ht₀ u).1
    · rcases hloc d t₀ ht₀ with h | ⟨-, c, σ, hσ, -, -, -, h⟩
      · exact (hκ.smooth_field d t₀ ht₀).congr_of_eventuallyEq (h.mono fun t ht => (ht u).2)
          (h.self_of_nhdsWithin ht₀ u).2
      · exact ((hGc c).contDiffAt.comp_contDiffWithinAt t₀
          (contDiffWithinAt_const.prodMk hσ)).congr_of_eventuallyEq (h.mono fun t ht => (ht u).2)
          (h.self_of_nhdsWithin ht₀ u).2
    · rcases hloc d t₀ ht₀ with h | ⟨-, c, σ, hσ, hσd, hσ0, -, h⟩
      · rw [Filter.EventuallyEq.derivWithin_eq (h.mono fun t ht => (ht u).1)
          (h.self_of_nhdsWithin ht₀ u).1, (h.self_of_nhdsWithin ht₀ u).2]
        exact hκ.independent d t₀ ht₀
      · have hd : HasDerivWithinAt (fun t => F c (φ u, σ t))
            (derivWithin σ (slabTimes d) t₀ • deriv (fun s => F c (φ u, s)) (σ t₀))
            (slabTimes d) t₀ :=
          (((hs (φ u)).contDiff c).differentiable (by simp) (σ t₀)).hasDerivAt
            |>.scomp_hasDerivWithinAt t₀ (hσ.differentiableWithinAt (by simp)).hasDerivWithinAt
        rw [Filter.EventuallyEq.derivWithin_eq (h.mono fun t ht => (ht u).1)
          (h.self_of_nhdsWithin ht₀ u).1, hd.derivWithin (uniqueDiffOn_slabTimes d t₀ ht₀),
          (h.self_of_nhdsWithin ht₀ u).2]
        have hi := (hs (φ u)).independent c _ hσ0
        rw [(hs (φ u)).derivWithin_eq c hσ0] at hi
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hi
          (x * derivWithin σ (slabTimes d) t₀) y (by rw [mul_smul]; exact hxy)
        exact ⟨(mul_eq_zero.1 h1).resolve_right hσd, h2⟩
    · have key : ∀ d, ∀ t ∈ slabTimes d, (κ d t 2 ∉ M ∧ B d (u, t) = κ d t) ∨
          ∃ c, ∃ s ∈ slabTimes c, κ d t 2 ∈ M ∧ X c s = κ d t ∧ B d (u, t) = F c (φ u, s) := by
        intro d t ht
        by_cases hm : κ d t 2 ∈ M
        · obtain ⟨c, s, hs'', he', -⟩ := hread d t ht hm
          refine .inr ⟨c, s, hs'', hm, he', ?_⟩
          simp only [hB]
          rw [← he', hΘ u c s hs'' (he'.symm ▸ hm)]
        · exact .inl ⟨hm, congrArg Prod.fst (hout u (κ d t, V d t) hm)⟩
      have mixed : ∀ {x : E} {c₁ s₁}, x 2 ∉ M → s₁ ∈ slabTimes c₁ → X c₁ s₁ 2 ∈ M →
          x ≠ F c₁ (φ u, s₁) := fun {x c₁ s₁} hx hs₁ hm he₁ => by
        have := (hzη (φ u) (hφ u) c₁ s₁ hs₁ (.inl (he₁ ▸ hx))).1
        rw [(hF0 _ _ hs₁).1] at this
        exact hx (by rw [he₁, this]; exact hm)
      rcases key c s hs' with ⟨hm, hc⟩ | ⟨c₁, s₁, hs₁, hm, hX₁, hc⟩ <;>
        rcases key d t ht with ⟨hm', hd⟩ | ⟨c₂, t₂, ht₂, hm', hX₂, hd⟩
      · exact hκ.eq_imp c d s hs' t ht (hc ▸ hd ▸ he)
      · exact absurd (hc ▸ hd ▸ he) (mixed hm ht₂ (hX₂.symm ▸ hm'))
      · exact absurd (hc ▸ hd ▸ he).symm (mixed hm' hs₁ (hX₁.symm ▸ hm))
      · refine hκ.eq_imp c d s hs' t ht ?_
        obtain ⟨rfl, h'⟩ := (hs (φ u)).eq_imp c₁ c₂ s₁ hs₁ t₂ ht₂ (hc ▸ hd ▸ he)
        rw [← hX₁, ← hX₂]
        rcases h' with rfl | ⟨⟨i, rfl⟩, j, rfl⟩
        · rfl
        · simpa using ((hX.periodic i).int_mul j s₁).symm
    · rcases hloc (.inl i) t (Ioo_subset_Icc_self ht) with h | ⟨hm, c, σ, -, -, hσ0, heσ, h⟩
      · rw [(h.self_of_nhdsWithin (Ioo_subset_Icc_self ht) u).1]
        exact hκ.arc_mem_slab i t ht
      · rw [(h.self_of_nhdsWithin (Ioo_subset_Icc_self ht) u).1]
        rcases c with j | j
        · refine (hs (φ u)).arc_mem_slab j _ ?_
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hσ0 with h0 | h0 | h0
          rotate_left 2
          · exact h0
          all_goals
            exfalso
            rw [h0] at heσ
            first
            | (have := hX.end_height j 0; simp only [Fin.val_zero, Nat.cast_zero] at this
               rw [heσ, tangleBoundaryPoint_two] at this
               rw [this] at hm; split_ifs at hm <;> linarith [hm.1, hm.2])
            | (have := hX.end_height j 1; simp only [Fin.val_one, Nat.cast_one] at this
               rw [heσ, tangleBoundaryPoint_two] at this
               rw [this] at hm; split_ifs at hm <;> linarith [hm.1, hm.2])
        · exact (hs (φ u)).circle_mem_slab j _
    · rcases hloc (.inr i) t (mem_univ t) with h | ⟨hm, c, σ, -, -, hσ0, heσ, h⟩
      · rw [(h.self_of_nhdsWithin (mem_univ t) u).1]
        exact hκ.circle_mem_slab i t
      · rw [(h.self_of_nhdsWithin (mem_univ t) u).1]
        rcases c with j | j
        · refine (hs (φ u)).arc_mem_slab j _ ?_
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hσ0 with h0 | h0 | h0
          rotate_left 2
          · exact h0
          all_goals
            exfalso
            rw [h0] at heσ
            first
            | (have := hX.end_height j 0; simp only [Fin.val_zero, Nat.cast_zero] at this
               rw [heσ, tangleBoundaryPoint_two] at this
               rw [this] at hm; split_ifs at hm <;> linarith [hm.1, hm.2])
            | (have := hX.end_height j 1; simp only [Fin.val_one, Nat.cast_one] at this
               rw [heσ, tangleBoundaryPoint_two] at this
               rw [this] at hm; split_ifs at hm <;> linarith [hm.1, hm.2])
        · exact (hs (φ u)).circle_mem_slab j _
  refine ⟨fun d t => B d (1, t), fun d t => C d (1, t), hband 1,
    ⟨B, C, ⟨fun d => ?_, fun d => ?_, hband⟩, fun d t ht => ⟨?_, rfl, rfl⟩⟩, ?_⟩
  · rintro ⟨u₀, t₀⟩ ⟨-, ht₀⟩
    rcases hloc d t₀ ht₀ with h | ⟨-, c, σ, hσ, -, -, -, h⟩
    all_goals
      have hev : ∀ᶠ p in 𝓝[univ ×ˢ slabTimes d] (u₀, t₀), _ :=
        (continuousWithinAt_snd.tendsto_nhdsWithin fun p hp => hp.2).eventually h
    · exact ((hκ.smooth d t₀ ht₀).comp (u₀, t₀) contDiffWithinAt_snd fun p hp => hp.2
        ).congr_of_eventuallyEq (hev.mono fun p hp => (hp p.1).1)
        (h.self_of_nhdsWithin ht₀ u₀).1
    · exact ((hFc c).contDiffAt.comp_contDiffWithinAt (u₀, t₀)
        ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffWithinAt.prodMk
          (hσ.comp (u₀, t₀) contDiffWithinAt_snd fun p hp => hp.2))).congr_of_eventuallyEq
        (hev.mono fun p hp => (hp p.1).1) (h.self_of_nhdsWithin ht₀ u₀).1
  · rintro ⟨u₀, t₀⟩ ⟨-, ht₀⟩
    rcases hloc d t₀ ht₀ with h | ⟨-, c, σ, hσ, -, -, -, h⟩
    all_goals
      have hev : ∀ᶠ p in 𝓝[univ ×ˢ slabTimes d] (u₀, t₀), _ :=
        (continuousWithinAt_snd.tendsto_nhdsWithin fun p hp => hp.2).eventually h
    · exact ((hκ.smooth_field d t₀ ht₀).comp (u₀, t₀) contDiffWithinAt_snd fun p hp => hp.2
        ).congr_of_eventuallyEq (hev.mono fun p hp => (hp p.1).2)
        (h.self_of_nhdsWithin ht₀ u₀).2
    · exact ((hGc c).contDiffAt.comp_contDiffWithinAt (u₀, t₀)
        ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffWithinAt.prodMk
          (hσ.comp (u₀, t₀) contDiffWithinAt_snd fun p hp => hp.2))).congr_of_eventuallyEq
        (hev.mono fun p hp => (hp p.1).2) (h.self_of_nhdsWithin ht₀ u₀).2
  · simp only [hB, hC]
    by_cases hm : κ d t 2 ∈ M
    · obtain ⟨c, s, hs', he, heU⟩ := hread d t ht hm
      rw [← he, hΘ 0 c s hs' (he.symm ▸ hm), hφ0, (hF0 c s hs').1, (hF0 c s hs').2, heU]
      exact ⟨rfl, rfl⟩
    · rw [hout 0 _ hm]
      exact ⟨rfl, rfl⟩
  ext x
  rw [mem_slabFramedPoints, mem_union]
  constructor
  · rintro ⟨d, t, ht, rfl⟩
    by_cases hm : κ d t 2 ∈ M
    · obtain ⟨c, s, hs', he, -⟩ := hread d t ht hm
      refine .inr ⟨mem_slabFramedPoints.2 ⟨c, s, hs', ?_⟩, ?_⟩
      · simp only [hB, hC]
        rw [← he, hΘ 1 c s hs' (he.symm ▸ hm), hφ1, (hF1 c s hs').1, (hF1 c s hs').2]
      · show B d (1, t) 2 ∈ M
        simp only [hB]
        rw [← he, hΘ 1 c s hs' (he.symm ▸ hm), hφ1]
        by_contra hout'
        have := (hzη 1 ⟨zero_le_one, le_rfl⟩ c s hs' (.inl hout')).1
        rw [(hF0 c s hs').1, he] at this
        exact hout' (this ▸ hm)
    · have := hout 1 (κ d t, V d t) hm
      refine .inl ⟨mem_slabFramedPoints.2 ⟨d, t, ht, ?_⟩, ?_⟩
      · simp only [hB, hC, this]
      · show B d (1, t) 2 ∉ M
        simpa only [hB, this] using hm
  · rintro (⟨hx, hm⟩ | ⟨hx, hm⟩) <;> obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 hx
    · refine ⟨d, t, ht, ?_⟩
      simp only [hB, hC, hout 1 (κ d t, V d t) hm]
    · -- a point of `X'` comes from the point of `X` with the same parameters
      have h0 : X d t 2 ∈ M := by
        by_contra h0
        obtain ⟨h1, -⟩ := hzη 1 ⟨zero_le_one, le_rfl⟩ d t ht (.inr (by rwa [(hF0 d t ht).1]))
        rw [(hF0 d t ht).1, (hF1 d t ht).1] at h1
        exact h0 (h1 ▸ hm)
      obtain ⟨d', t', ht', he⟩ : ∃ d', ∃ t' ∈ slabTimes d', (κ d' t', V d' t') = (X d t, U d t) :=
        mem_slabFramedPoints.1 (hshare.ge ⟨mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩, h0⟩).1
      refine ⟨d', t', ht', ?_⟩
      simp only [hB, hC]
      rw [he, hΘ 1 d t ht h0, hφ1, (hF1 d t ht).1, (hF1 d t ht).2]

end Canon
