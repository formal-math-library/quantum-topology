import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabCompanion
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabGeneric
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SmoothingPush

/-!
# Smoothings of generic bands are generic

Outside a clear straight box the smoothed band has the points of the crossed one, and inside it is
level and has no double point.

## Main results

* `Canon.IsStraightBand.isGeneric_of_smoothing`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace Skein

/-- Outside the core the model of either smoothing is the crossing. -/
lemma mem_crossingModel_of_notMem_core {β : Bool} {q : E}
    (hq : q ∈ smoothingModelOf β ∩ modelBox) (h : 3 / 4 < |q 0| ∨ 3 / 4 < |q 1|) :
    q ∈ crossingModel ∩ modelBox := by
  have hc : smoothingTurn β q ∉ smoothingCore := fun hm => by
    rcases h with h | h
    · exact absurd hm.1 (by simp [h])
    · exact absurd hm.2.1 (by simp [h])
  have hA : smoothingTurn β q ∈ smoothingModelA ∩ modelBox := by
    constructor
    · rw [← smoothingTurn_preimage_smoothingModelOf β, mem_preimage, smoothingTurn_smoothingTurn]
      exact hq.1
    · rw [← mem_preimage, smoothingTurn_preimage_modelBox]
      exact hq.2
  have hX := (crossingModel_diff_core.symm.subset ⟨hA, hc⟩).1.1
  rw [← mem_preimage, smoothingTurn_preimage_crossingModel] at hX
  exact ⟨hX, hq.2⟩

end Skein

variable {n m a l a' l' : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
  {e' : Fin a' × Fin 2 ≃ Fin n ⊕ Fin m} {γ' W' : Fin a' ⊕ Fin l' → ℝ → E}
  {p : E} {ε : ℝ} {K : Set (E × E)} {β : Bool}

namespace IsSlabModel

variable (hm' : IsSlabModel (slabBoxPoint p ε) (Skein.smoothingModelOf β) K γ' W')

include hm'

/-- A point of the smoothed band seen over the open square is level with the centre. -/
lemma apply_one_eq_of_smoothing (hK : IsClearBox p ε K) {c : Fin a' ⊕ Fin l'} {t : ℝ}
    (ht : t ∈ slabTimes c) (h0 : |γ' c t 0 - p 0| < ε) (h2 : |γ' c t 2 - p 2| < ε) :
    γ' c t 1 = p 1 := by
  rcases hm'.framedPoints_eq.subset (mem_iUnion.2 ⟨c, t, ht, rfl⟩) with hk | ⟨q, hq, he⟩
  · rcases hK _ hk with h | h
    exacts [absurd h h0.not_ge, absurd h h2.not_ge]
  · obtain ⟨σ, w, -, -, rfl⟩ := Skein.exists_smoothingStrand_eq hq
    have := (congrArg Prod.fst he).symm
    dsimp only at this
    simp [this, Skein.smoothingStrand]

/-- Away from the middle of the square the smoothed band has points of the crossed one. -/
lemma exists_eq_of_smoothing (hε : 0 < ε)
    (hm : IsSlabModel (slabBoxPoint p ε) Skein.crossingModel K γ W)
    {c : Fin a' ⊕ Fin l'} {t : ℝ} (ht : t ∈ slabTimes c)
    (hout : 3 / 4 * ε < |γ' c t 0 - p 0| ∨ 3 / 4 * ε < |γ' c t 2 - p 2|) :
    ∃ d, ∃ s ∈ slabTimes d, γ d s = γ' c t := by
  have key : ∃ x ∈ slabFramedPoints γ W, x.1 = γ' c t := by
    rw [hm.framedPoints_eq]
    rcases hm'.framedPoints_eq.subset (mem_iUnion.2 ⟨c, t, ht, rfl⟩) with hk | ⟨q, hq, he⟩
    · exact ⟨_, .inl hk, rfl⟩
    · have he' : slabBoxPoint p ε q = γ' c t := congrArg Prod.fst he
      refine ⟨_, .inr ⟨q, Skein.mem_crossingModel_of_notMem_core hq ?_, rfl⟩, he'⟩
      rw [← he'] at hout
      simpa [abs_mul, abs_of_pos hε, mul_comm ε, hε] using hout
  obtain ⟨x, hx, hx1⟩ := key
  obtain ⟨d, s, hs, rfl⟩ := mem_iUnion.1 hx
  exact ⟨d, s, hs, hx1⟩

end IsSlabModel

namespace IsStraightBand

lemma deriv_tangle_shadow (h : IsStraightBand e γ W) (c : Fin a ⊕ Fin l) (t : ℝ) :
    deriv (h.tangle.shadow c) t = frontProjection (deriv (γ c) t) := by
  cases c <;> exact h.tangle.deriv_shadow_eq _ t

/-- A band that is level over a square and elsewhere has points of a band with a generic projection
has a generic projection. -/
theorem isGeneric_of_level (h : IsStraightBand e γ W) (h' : IsStraightBand e' γ' W')
    (hg : h.tangle.IsGeneric) (hε : 0 < ε)
    (hlevel : ∀ (c : Fin a' ⊕ Fin l') (t : ℝ), t ∈ slabTimes c →
      |γ' c t 0 - p 0| < ε → |γ' c t 2 - p 2| < ε → γ' c t 1 = p 1)
    (hcopy : ∀ (c : Fin a' ⊕ Fin l') (t : ℝ), t ∈ slabTimes c →
      3 / 4 * ε < |γ' c t 0 - p 0| ∨ 3 / 4 * ε < |γ' c t 2 - p 2| →
      ∃ d, ∃ s ∈ slabTimes d, γ d s = γ' c t) :
    h'.tangle.IsGeneric := by
  have hdom : ∀ c : Fin a' ⊕ Fin l', ∀ t, t ∈ h'.tangle.domain c → t ∈ slabTimes c := fun c t ht =>
    by cases c <;> [exact ht; exact mem_univ t]
  -- off the square and the faces the points are points of the crossed band, with its directions
  have himage : ∀ (c : Fin a' ⊕ Fin l') (t : ℝ), t ∈ slabTimes c →
      ¬ (|γ' c t 0 - p 0| < ε ∧ |γ' c t 2 - p 2| < ε) → γ' c t 2 ∈ Ioo (0 : ℝ) 1 →
      ∃ d s, s ∈ h.tangle.domain d ∧ γ d s = γ' c t ∧
        ∃ r : ℝ, r ≠ 0 ∧ deriv (h'.tangle.shadow c) t = r • deriv (h.tangle.shadow d) s := by
    intro c t ht hsq hz
    have hnear : ∀ᶠ u in 𝓝[slabTimes c] t,
        3 / 4 * ε < |γ' c u 0 - p 0| ∨ 3 / 4 * ε < |γ' c u 2 - p 2| := by
      have hcont : ∀ i : Fin 3, Tendsto (fun u => |γ' c u i - p i|) (𝓝[slabTimes c] t)
          (𝓝 |γ' c t i - p i|) := fun i =>
        ((((EuclideanSpace.proj i).continuous.comp (h'.contDiff c).continuous).sub
          continuous_const).abs.tendsto t).mono_left nhdsWithin_le_nhds
      rcases not_and_or.1 hsq with h0 | h2
      · exact ((hcont 0).eventually_const_lt (by linarith [not_lt.1 h0])).mono fun _ => .inl
      · exact ((hcont 2).eventually_const_lt (by linarith [not_lt.1 h2])).mono fun _ => .inr
    obtain ⟨d, σ, hσ, hσd, hσt, hev⟩ := h'.toIsSlabBand.exists_readParam h.toIsSlabBand
      (g := γ) h.contDiff (fun _ => eqOn_refl _ _) ht hz
      ((hnear.and self_mem_nhdsWithin).mono fun u hu =>
        hcopy c u hu.2 hu.1)
    have hd : deriv (γ' c) t = derivWithin σ (slabTimes c) t • deriv (γ d) (σ t) := by
      rw [← h'.derivWithin_eq c ht]
      refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_slabTimes c t ht)
      refine ((((h.contDiff d).differentiable (by simp) (σ t)).hasDerivAt.scomp_hasDerivWithinAt t
        (hσ.differentiableWithinAt (by simp)).hasDerivWithinAt)).congr_of_eventuallyEq ?_
        (hev.self_of_nhdsWithin ht).2.symm
      exact hev.mono fun u hu => hu.2.symm
    obtain ⟨j, hj, hr⟩ := Tangle.exists_reduce_eq_add (T := h.tangle) d (σ t)
    refine ⟨d, Tangle.reduce (T := h.tangle) d (σ t),
      Tangle.reduce_mem_domain (by cases d <;> exact hσt), ?_, _, hσd, ?_⟩
    · rw [← (hev.self_of_nhdsWithin ht).2, hr, ← h.tangle_curve]
      exact h.tangle.curve_add_period hj _
    · rw [hr, Tangle.deriv_shadow_add_period hj, h.deriv_tangle_shadow, h'.deriv_tangle_shadow, hd,
        map_smul]
  -- at the faces the band is upright at the standard points
  have hface : ∀ (c : Fin a' ⊕ Fin l') (t : ℝ), t ∈ slabTimes c →
      γ' c t 2 ∉ Ioo (0 : ℝ) 1 → γ' c t 1 = 0 ∧ deriv (γ' c) t 2 ≠ 0 := by
    intro c t ht hz
    rcases c with i | i
    · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
        rcases eq_or_lt_of_le ht.1 with h0 | h0
        · exact ⟨0, by simp [← h0]⟩
        · rcases eq_or_lt_of_le ht.2 with h1 | h1
          · exact ⟨1, by simp [h1]⟩
          · exact absurd (h'.arc_mem_slab i t ⟨h0, h1⟩) hz
      refine ⟨?_, fun he => ?_⟩
      · have := h'.tangle.arc_endpoint i b
        simp only [IsStraightBand.tangle_arc] at this
        rw [this]
        rcases h'.tangle.endpoint (i, b) with j | j <;> simp [tangleBoundaryPoint]
      · have := h'.transverse i b
        rw [show derivWithin (γ' (.inl i)) (Icc 0 1) _ = _ from h'.derivWithin_eq (.inl i) ht,
          he] at this
        simp at this
    · exact absurd (h'.circle_mem_slab i t) hz
  -- two branches that meet are off the square and the faces
  have hmeet : ∀ P Q : h'.tangle.Component × ℝ, P.2 ∈ h'.tangle.domain P.1 →
      Q.2 ∈ h'.tangle.domain Q.1 → P ≠ Q → h'.tangle.Meets P Q →
      γ' P.1 P.2 ≠ γ' Q.1 Q.2 ∧ (γ' P.1 P.2 0 = γ' Q.1 Q.2 0 ∧ γ' P.1 P.2 2 = γ' Q.1 Q.2 2) ∧
        ¬ (|γ' P.1 P.2 0 - p 0| < ε ∧ |γ' P.1 P.2 2 - p 2| < ε) ∧
        γ' P.1 P.2 2 ∈ Ioo (0 : ℝ) 1 := by
    intro P Q hP hQ hne hM
    obtain ⟨e0, e2⟩ : γ' P.1 P.2 0 = γ' Q.1 Q.2 0 ∧ γ' P.1 P.2 2 = γ' Q.1 Q.2 2 := by
      simpa [Tangle.Meets, Tangle.shadow, h'.tangle_curve] using hM
    have hne' : γ' P.1 P.2 ≠ γ' Q.1 Q.2 := fun he => hne <| h'.tangle.injOn hP hQ <| by
      simpa [← h'.tangle_curve, Tangle.curve] using he
    have h1 : γ' P.1 P.2 1 ≠ γ' Q.1 Q.2 1 := fun e1 => hne' <| by
      ext i
      fin_cases i
      exacts [e0, e1, e2]
    refine ⟨hne', ⟨e0, e2⟩, fun ⟨a0, a2⟩ => h1 ?_, by_contra fun hz => h1 ?_⟩
    · rw [hlevel _ _ (hdom _ _ hP) a0 a2,
        hlevel _ _ (hdom _ _ hQ) (e0 ▸ a0) (e2 ▸ a2)]
    · rw [(hface _ _ (hdom _ _ hP) hz).1, (hface _ _ (hdom _ _ hQ) (e2 ▸ hz)).1]
  refine ⟨fun c t ht hd => ?_, fun P Q R hP hQ hR hPQ hPR => ?_,
    fun P Q hP hQ hne hM hcross => ?_⟩
  · replace ht := hdom c t ht
    by_cases hz : γ' c t 2 ∈ Ioo (0 : ℝ) 1
    swap
    · replace hd := (h'.deriv_tangle_shadow c t).symm.trans hd
      exact (hface c t ht hz).2 (congrArg Prod.snd hd)
    by_cases hsq : |γ' c t 0 - p 0| < ε ∧ |γ' c t 2 - p 2| < ε
    · replace hd := (h'.deriv_tangle_shadow c t).symm.trans hd
      have hd1 : deriv (γ' c) t 1 = 0 := by
        have hev : ∀ᶠ u in 𝓝[slabTimes c] t, γ' c u 1 = p 1 := by
          have hcont : ∀ i : Fin 3, Tendsto (fun u => |γ' c u i - p i|) (𝓝[slabTimes c] t)
              (𝓝 |γ' c t i - p i|) := fun i =>
            ((((EuclideanSpace.proj i).continuous.comp (h'.contDiff c).continuous).sub
              continuous_const).abs.tendsto t).mono_left nhdsWithin_le_nhds
          filter_upwards [(hcont 0).eventually_lt_const hsq.1, (hcont 2).eventually_lt_const hsq.2,
            self_mem_nhdsWithin] with u u0 u2 hu
          exact hlevel _ _ hu u0 u2
        have hproj := ((EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          ((h'.contDiff c).differentiable (by simp) t).hasDerivAt).hasDerivWithinAt
          (s := slabTimes c)
        exact (uniqueDiffOn_slabTimes c t ht).eq_deriv _ hproj <|
          (hasDerivWithinAt_const t (slabTimes c) (p 1)).congr_of_eventuallyEq hev
            (hlevel _ _ ht hsq.1 hsq.2)
      refine h'.deriv_ne_zero c ht ?_
      rw [h'.derivWithin_eq c ht]
      ext i
      fin_cases i
      exacts [congrArg Prod.fst hd, hd1, congrArg Prod.snd hd]
    · obtain ⟨d, s, hs, -, r, hr, he⟩ := himage c t ht hsq hz
      rw [he, smul_eq_zero] at hd
      exact (hd.resolve_left hr |> hg.immersed d s hs)
  · by_contra hall
    push Not at hall
    obtain ⟨n₁, ⟨e0, e2⟩, hsq, hz⟩ := hmeet P Q hP hQ hall.1 hPQ
    obtain ⟨n₂, ⟨f0, f2⟩, -, -⟩ := hmeet P R hP hR hall.2.1 hPR
    obtain ⟨n₃, -⟩ := hmeet Q R hQ hR hall.2.2 (hPQ.symm.trans hPR)
    obtain ⟨p₁, t₁, h₁, he₁, -⟩ := himage _ _ (hdom _ _ hP) hsq hz
    obtain ⟨p₂, t₂, h₂, he₂, -⟩ := himage _ _ (hdom _ _ hQ) (by rwa [← e0, ← e2]) (e2 ▸ hz)
    obtain ⟨p₃, t₃, h₃, he₃, -⟩ := himage _ _ (hdom _ _ hR) (by rwa [← f0, ← f2]) (f2 ▸ hz)
    rcases hg.double (p₁, t₁) (p₂, t₂) (p₃, t₃) h₁ h₂ h₃
      (by simp [Tangle.Meets, Tangle.shadow, h.tangle_curve, he₁, he₂, e0, e2])
      (by simp [Tangle.Meets, Tangle.shadow, h.tangle_curve, he₁, he₃, f0, f2]) with he | he | he
    · cases he; exact n₁ (he₁.symm.trans he₂)
    · cases he; exact n₂ (he₁.symm.trans he₃)
    · cases he; exact n₃ (he₂.symm.trans he₃)
  · obtain ⟨hne', ⟨e0, e2⟩, hsq, hz⟩ := hmeet P Q hP hQ hne hM
    obtain ⟨p₁, t₁, h₁, he₁, r₁, hr₁, d₁⟩ := himage _ _ (hdom _ _ hP) hsq hz
    obtain ⟨p₂, t₂, h₂, he₂, r₂, hr₂, d₂⟩ :=
      himage _ _ (hdom _ _ hQ) (by rwa [← e0, ← e2]) (e2 ▸ hz)
    refine hg.transverse (p₁, t₁) (p₂, t₂) h₁ h₂ (fun he => ?_)
      (by simp [Tangle.Meets, Tangle.shadow, h.tangle_curve, he₁, he₂, e0, e2]) ?_
    · cases he; exact hne' (he₁.symm.trans he₂)
    · rw [d₁, d₂] at hcross
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hcross
      refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero hr₁ hr₂)
      linear_combination hcross

/-- A band smoothed in a clear box has a generic projection when the crossed band has. -/
theorem isGeneric_of_smoothing (h : IsStraightBand e γ W) (h' : IsStraightBand e' γ' W')
    (hg : h.tangle.IsGeneric) (hε : 0 < ε) (hK : IsClearBox p ε K)
    (hm : IsSlabModel (slabBoxPoint p ε) Skein.crossingModel K γ W)
    (hm' : IsSlabModel (slabBoxPoint p ε) (Skein.smoothingModelOf β) K γ' W') :
    h'.tangle.IsGeneric :=
  h.isGeneric_of_level h' hg hε (fun _ _ ht => hm'.apply_one_eq_of_smoothing hK ht)
    fun _ _ ht => hm'.exists_eq_of_smoothing hε hm ht

end IsStraightBand

end Canon
