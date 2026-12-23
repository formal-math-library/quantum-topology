import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.DisjointUnion
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.EndBand
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.SeparatedFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.StraightExistence

/-!
# Straight embeddings joined along given paths of their ends

Two straight embeddings of a bordism are interpolated linearly, the ends following given paths of
embeddings, and separated in fresh coordinates away from the ends: the two are joined by a family
of straight embeddings with these ends and times moving linearly.

## Main definitions

* `Canon.Bordism.IsEndPath`: a smooth path of embeddings of a closed manifold.

## Main results

* `Canon.Bordism.IsStraight.exists_family`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold

variable {d : ℕ} {M N Z : ClosedManifold d} {W : UnorientedBordism M N}

/-- A family over the line of maps of a closed manifold into one `ℝ^R`, smooth in the parameter
and the point together, whose members over `[0, 1]` are injective immersions. -/
def IsEndPath (A : ℝ → M.carrier → ℕ → ℝ) : Prop :=
  ∃ R, (∀ t x j, R ≤ j → A t x j = 0) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin R → ℝ) ∞
      (fun q : ℝ × M.carrier ↦ fun j : Fin R ↦ A q.1 q.2 j) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, Injective (A t) ∧
      ∀ x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin R → ℝ) (fun x (j : Fin R) ↦ A t x j) x)

/-- What the linear interpolation lacks in a collar. -/
def endCorrection (R : ℕ) (δ : ℝ) (A : ℝ → Z.carrier → ℕ → ℝ) (t : ℝ) (p : Z.Collar) :
    (Fin R → ℝ) × ℝ :=
  (endCutoff (halfLineCoord p.2 / δ) •
    fun j : Fin R ↦ A t p.1 j - (1 - t) * A 0 p.1 j - t * A 1 p.1 j, 0)

/-- The correction of an end is smooth in the moment and the point together. -/
theorem contMDiff_endCorrection {R : ℕ} {δ : ℝ} {A : ℝ → Z.carrier → ℕ → ℝ}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin R → ℝ) ∞
      (fun q : ℝ × Z.carrier ↦ fun j : Fin R ↦ A q.1 q.2 j)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞
      fun q : ℝ × Z.Collar ↦ endCorrection R δ A q.1 q.2 := by
  have hf : ContDiff ℝ ∞ fun x : ℝ × ℝ × (Fin R → ℝ) × (Fin R → ℝ) × (Fin R → ℝ) ↦
      (endCutoff (x.2.1 / δ) • fun j ↦ x.2.2.1 j - (1 - x.1) * x.2.2.2.1 j - x.1 * x.2.2.2.2 j,
        (0 : ℝ)) :=
    (((contDiff_endCutoff.comp ((contDiff_fst.comp contDiff_snd).div_const δ))).smul
      (contDiff_pi.2 fun j ↦ by fun_prop)).prodMk contDiff_const
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) (𝓡 d) ∞
      fun q : ℝ × Z.Collar ↦ q.2.1 := contMDiff_fst.comp contMDiff_snd
  refine (hf.contMDiff.comp (contMDiff_fst.prodMk_space
    ((contMDiff_halfLineCoord.comp (contMDiff_snd.comp contMDiff_snd)).prodMk_space
      ((hA.comp (contMDiff_fst.prodMk hp)).prodMk_space
        ((hA.comp ((contMDiff_const (c := (0 : ℝ))).prodMk hp)).prodMk_space
          (hA.comp ((contMDiff_const (c := (1 : ℝ))).prodMk hp))))))).congr fun q ↦ ?_
  rfl

variable {a₀ a₁ : M.carrier → ℕ → ℝ} {b₀ b₁ : N.carrier → ℕ → ℝ} {p₀ p₁ q₀ q₁ η₀ η₁ : ℝ}
  {ι₀ ι₁ : W.carrier → (ℕ → ℝ) × ℝ}

/-- Two straight embeddings are joined by straight embeddings whose ends follow given paths and
whose times move linearly. -/
theorem IsStraight.exists_family (h : IsStraight W a₀ b₀ p₀ q₀ η₀ ι₀)
    (h' : IsStraight W a₁ b₁ p₁ q₁ η₁ ι₁) {A : ℝ → M.carrier → ℕ → ℝ}
    {B : ℝ → N.carrier → ℕ → ℝ} (hA : IsEndPath A) (hB : IsEndPath B)
    (hA₀ : A 0 = a₀) (hA₁ : A 1 = a₁) (hB₀ : B 0 = b₀) (hB₁ : B 1 = b₁) :
    ∃ (F : (Fin 1 → ℝ) → W.carrier → (ℕ → ℝ) × ℝ) (ε : ℝ), IsSmoothFamily W F ∧
      (∀ s, s 0 = 0 → F s = ι₀) ∧ (∀ s, s 0 = 1 → F s = ι₁) ∧
      ∀ s, s 0 ∈ Icc (0 : ℝ) 1 → IsStraight W (A (s 0)) (B (s 0))
        ((1 - s 0) * p₀ + s 0 * p₁) ((1 - s 0) * q₀ + s 0 * q₁) ε (F s) := by
  obtain ⟨R₀, hi₀⟩ := h.exists_immersed
  obtain ⟨R₁, hi₁⟩ := h'.exists_immersed
  obtain ⟨RA, hAz, hAs, hAe⟩ := hA
  obtain ⟨RB, hBz, hBs, hBe⟩ := hB
  set R := max (max R₀ R₁) (max RA RB)
  replace hi₀ : IsImmersedIn W R ι₀ :=
    hi₀.mono ((le_max_left _ _).trans (le_max_left _ _))
  replace hi₁ : IsImmersedIn W R ι₁ :=
    hi₁.mono ((le_max_right _ _).trans (le_max_left _ _))
  -- the paths in the common coordinates
  have hup : ∀ {Z : ClosedManifold d} {RZ : ℕ} {C : ℝ → Z.carrier → ℕ → ℝ}, RZ ≤ R →
      (∀ t x j, RZ ≤ j → C t x j = 0) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin RZ → ℝ) ∞
        (fun q : ℝ × Z.carrier ↦ fun j : Fin RZ ↦ C q.1 q.2 j) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
        Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin RZ → ℝ) (fun x (j : Fin RZ) ↦ C t x j) x)) →
      (∀ t x j, R ≤ j → C t x j = 0) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin R → ℝ) ∞
          (fun q : ℝ × Z.carrier ↦ fun j : Fin R ↦ C q.1 q.2 j) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
          Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin R → ℝ) (fun x (j : Fin R) ↦ C t x j) x) := by
    intro Z RZ C hle hz hs hd
    have hs' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin R → ℝ) ∞
        (fun q : ℝ × Z.carrier ↦ fun j : Fin R ↦ C q.1 q.2 j) :=
      contMDiff_pi_space.2 fun j ↦ by
        by_cases hj : (j : ℕ) < RZ
        · exact contMDiff_pi_space.1 hs ⟨j, hj⟩
        · exact (contMDiff_const (c := (0 : ℝ))).congr fun q ↦ hz q.1 q.2 j (not_lt.1 hj)
    refine ⟨fun t x j hj ↦ hz t x j (hle.trans hj), hs', fun t ht x u v huv ↦ hd t ht x ?_⟩
    let π : (Fin R → ℝ) →L[ℝ] Fin RZ → ℝ := .pi fun i ↦ .proj (Fin.castLE hle i)
    have hC : MDifferentiableAt (𝓡 d) 𝓘(ℝ, Fin R → ℝ) (fun x (j : Fin R) ↦ C t x j) x :=
      ((hs'.comp (contMDiff_const.prodMk contMDiff_id)) x).mdifferentiableAt (by simp)
    rw [show (fun x (j : Fin RZ) ↦ C t x j) = π ∘ fun x (j : Fin R) ↦ C t x j from rfl,
      (π.hasFDerivAt.hasMFDerivAt.comp x hC.hasMFDerivAt).mfderiv]
    exact congrArg π huv
  obtain ⟨hAz, hAs, hAd⟩ := hup ((le_max_left _ _).trans (le_max_right _ _)) hAz hAs
    fun t ht ↦ (hAe t ht).2
  obtain ⟨hBz, hBs, hBd⟩ := hup ((le_max_right _ _).trans (le_max_right _ _)) hBz hBs
    fun t ht ↦ (hBe t ht).2
  have hgap₀ : p₀ + η₀ ≤ q₀ - η₀ := h.separated
  have hgap₁ : p₁ + η₁ ≤ q₁ - η₁ := h'.separated
  have hη₀ := h.pos
  have hη₁ := h'.pos
  set δ := min 1 (min η₀ η₁) with hδdef
  have hδ : 0 < δ := lt_min one_pos (lt_min hη₀ hη₁)
  have hδ₀ : δ ≤ η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁ : δ ≤ η₁ := (min_le_right _ _).trans (min_le_right _ _)
  set G : ℝ × W.carrier → (Fin R → ℝ) × ℝ := fun q ↦
    (1 - q.1) • truncate R (ι₀ q.2) + q.1 • truncate R (ι₁ q.2) +
      endsExtend W (endCorrection R δ A q.1) (endCorrection R δ B q.1) q.2
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ G := by
    have hf : ContDiff ℝ ∞ fun x : ℝ × ((Fin R → ℝ) × ℝ) × ((Fin R → ℝ) × ℝ) ×
        ((Fin R → ℝ) × ℝ) ↦ (1 - x.1) • x.2.1 + x.1 • x.2.2.1 + x.2.2.2 := by fun_prop
    have h0 : ∀ (Z : ClosedManifold d) (C : ℝ → Z.carrier → ℕ → ℝ) (t : ℝ) (p : Z.Collar),
        1 / 2 ≤ halfLineCoord p.2 → endCorrection R δ C t p = 0 := fun Z C t p hp ↦ by
      rw [endCorrection, endCutoff_eq_zero
        ((le_div_iff₀ hδ).2 (by linarith [min_le_left 1 (min η₀ η₁)]))]
      simp
    exact hf.contMDiff.comp (contMDiff_fst.prodMk_space
      ((hi₀.contMDiff.comp contMDiff_snd).prodMk_space
        ((hi₁.contMDiff.comp contMDiff_snd).prodMk_space
          (contMDiff_endsExtend (contMDiff_endCorrection hAs) (contMDiff_endCorrection hBs)
            (h0 M A) (h0 N B)))))
  set P : ℝ → ℝ := fun t ↦ (1 - t) * p₀ + t * p₁
  set Q : ℝ → ℝ := fun t ↦ (1 - t) * q₀ + t * q₁
  have hGi : ∀ t p, halfLineCoord p.2 ≤ δ / 4 → G (t, W.inCollar p) =
      (fun j : Fin R ↦ A t p.1 j, P t + 1 * halfLineCoord p.2) := fun t p hp ↦ by
    simp only [G, endsExtend_inCollar, endCorrection,
      endCutoff_eq_one ((div_le_iff₀ hδ).2 (by linarith : halfLineCoord p.2 ≤ 1 / 4 * δ)),
      h.straight_in p (by linarith), h'.straight_in p (by linarith), one_smul, hA₀, hA₁]
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · simp [truncate]
    · simp [truncate, P]
      ring
  have hGo : ∀ t p, halfLineCoord p.2 ≤ δ / 4 → G (t, W.outCollar p) =
      (fun j : Fin R ↦ B t p.1 j, Q t + -1 * halfLineCoord p.2) := fun t p hp ↦ by
    simp only [G, endsExtend_outCollar, endCorrection,
      endCutoff_eq_one ((div_le_iff₀ hδ).2 (by linarith : halfLineCoord p.2 ≤ 1 / 4 * δ)),
      h.straight_out p (by linarith), h'.straight_out p (by linarith), one_smul, hB₀, hB₁]
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · simp [truncate]
    · simp [truncate, Q]
      ring
  have hGt : ∀ t w, (G (t, w)).2 = (1 - t) * (ι₀ w).2 + t * (ι₁ w).2 := fun t w ↦ by
    by_cases hwi : w ∈ range W.inCollar
    · obtain ⟨p, rfl⟩ := hwi
      simp [G, endCorrection, truncate]
    by_cases hwo : w ∈ range W.outCollar
    · obtain ⟨p, rfl⟩ := hwo
      simp [G, endCorrection, truncate]
    simp [G, endsExtend_of_notMem hwi hwo, truncate]
  have hPQ : ∀ t ∈ Icc (0 : ℝ) 1, P t < Q t := fun t ht ↦ by
    show (1 - t) * p₀ + t * p₁ < (1 - t) * q₀ + t * q₁
    rcases ht.1.lt_or_eq with h0 | h0
    · nlinarith [ht.2]
    · subst h0
      linarith
  have htime : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, (G (t, w)).2 ∈ Icc (P t) (Q t) ∧
      ((G (t, w)).2 = P t → ∃ x, W.inCollar (x, 0) = w) ∧
      ((G (t, w)).2 = Q t → ∃ y, W.outCollar (y, 0) = w) := by
    intro t ht w
    have h0 := h.time_mem w
    have h1 := h'.time_mem w
    rw [hGt]
    refine ⟨⟨by show (1 - t) * p₀ + t * p₁ ≤ _; nlinarith [h0.1, h1.1, ht.1, ht.2],
      by show _ ≤ (1 - t) * q₀ + t * q₁; nlinarith [h0.2, h1.2, ht.1, ht.2]⟩, fun he ↦ ?_,
      fun he ↦ ?_⟩
    · have he' : (1 - t) * ((ι₀ w).2 - p₀) + t * ((ι₁ w).2 - p₁) = 0 := by
        simp only [P] at he
        linarith
      rcases ht.1.lt_or_eq with hpos | hzero
      · refine h'.isEnd_in.eq_of_time_eq h'.injective hη₁ ?_
        nlinarith [h0.1, h1.1, ht.2]
      · subst hzero
        exact h.isEnd_in.eq_of_time_eq h.injective hη₀ (by linarith)
    · have he' : (1 - t) * (q₀ - (ι₀ w).2) + t * (q₁ - (ι₁ w).2) = 0 := by
        simp only [Q] at he
        linarith
      rcases ht.1.lt_or_eq with hpos | hzero
      · refine h'.isEnd_out.eq_of_time_eq h'.injective hη₁ ?_
        nlinarith [h0.2, h1.2, ht.2]
      · subst hzero
        exact h.isEnd_out.eq_of_time_eq h.injective hη₀ (by linarith)
  have hcoord : ∀ {Z : ClosedManifold d} {c : Z.Collar → W.carrier} {C : ℝ → Z.carrier → ℕ → ℝ}
      {b : ℝ → ℝ} {σ : ℝ}, IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c → σ ≠ 0 →
      (∀ t p, halfLineCoord p.2 ≤ δ / 4 → G (t, c p) =
        (fun j : Fin R ↦ C t p.1 j, b t + σ * halfLineCoord p.2)) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin R → ℝ) ∞
        (fun q : ℝ × Z.carrier ↦ fun j : Fin R ↦ C q.1 q.2 j) →
      ∀ t, (∀ x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin R → ℝ) (fun x (j : Fin R) ↦ C t x j) x)) →
      ∀ x, Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (fun w ↦ G (t, w))
        (c (x, 0))) := by
    intro Z c C b σ hc hσ hform hCs t hCd x
    refine injective_mfderiv_of_straight W hc (hGs.comp (contMDiff_const.prodMk contMDiff_id))
      (hCs.comp (contMDiff_const.prodMk contMDiff_id)) hCd (a := b t) hσ ?_
    filter_upwards [(isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd)).mem_nhds
      (show ((x, 0) : Z.Collar) ∈ (fun p : Z.Collar ↦ halfLineCoord p.2) ⁻¹' Iio (δ / 4) by
        simp [hδ])] with q hq
    exact hform t q (le_of_lt hq)
  have h04 : halfLineCoord (0 : EuclideanHalfSpace 1) ≤ δ / 4 := by simp; positivity
  have hCi : ∀ {Z : ClosedManifold d} {C : ℝ → Z.carrier → ℕ → ℝ},
      (∀ t x j, R ≤ j → C t x j = 0) → ∀ t, Injective (C t) → ∀ x y,
      (fun j : Fin R ↦ C t x j) = (fun j : Fin R ↦ C t y j) → x = y :=
    fun hz t hinj x y hxy ↦ hinj (funext fun j ↦ by
      by_cases hj : j < R
      · exact congrFun hxy ⟨j, hj⟩
      · rw [hz t x j (not_lt.1 hj), hz t y j (not_lt.1 hj)])
  set C := range (fun x ↦ W.inCollar (x, 0)) ∪ range (fun y ↦ W.outCollar (y, 0))
  have hC : IsCompact C :=
    (isCompact_range (W.isOpenEmbedding_inCollar.continuous.comp (by fun_prop))).union
      (isCompact_range (W.isOpenEmbedding_outCollar.continuous.comp (by fun_prop)))
  obtain ⟨U, hU, hCU, hUt⟩ := exists_isOpen_injOn_injective_mfderiv hGs
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hC
    (fun t ht v hv w hw hvw ↦ by
      simp only at hvw
      rcases hv with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hw with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [hGi t _ h04, hGi t _ h04] at hvw
        simp only [hCi hAz t (hAe t ht).1 x y (congrArg Prod.fst hvw)]
      · rw [hGi t _ h04, hGo t _ h04] at hvw
        exact absurd (by simpa using congrArg Prod.snd hvw) (hPQ t ht).ne
      · rw [hGo t _ h04, hGi t _ h04] at hvw
        exact absurd (by simpa using congrArg Prod.snd hvw) (hPQ t ht).ne'
      · rw [hGo t _ h04, hGo t _ h04] at hvw
        simp only [hCi hBz t (hBe t ht).1 x y (congrArg Prod.fst hvw)])
    (fun t ht w hw ↦ by
      rcases hw with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact hcoord W.isLocalDiffeomorph_inCollar one_ne_zero hGi hAs t (hAd t ht) x
      · exact hcoord W.isLocalDiffeomorph_outCollar (by norm_num) hGo hBs t (hBd t ht) y)
  obtain ⟨δi, hδi, hiU⟩ := exists_collar_subset W.isOpenEmbedding_inCollar.continuous hU
    fun x ↦ hCU (.inl ⟨x, rfl⟩)
  obtain ⟨δo, hδo, hoU⟩ := exists_collar_subset W.isOpenEmbedding_outCollar.continuous hU
    fun y ↦ hCU (.inr ⟨y, rfl⟩)
  set δ' := min (min δi δo) (δ / 4)
  have hδ' : 0 < δ' := lt_min (lt_min hδi hδo) (by positivity)
  have hδ'δ : δ' ≤ δ / 4 := min_le_right _ _
  obtain ⟨χ, hχ, hχ0⟩ := exists_endsCutoff W hδ'
  set a : ℝ → ℝ := fun t ↦ Real.smoothTransition t * Real.smoothTransition (1 - t)
  have hG₀ : ∀ w, G (0, w) = truncate R (ι₀ w) := fun w ↦ by
    by_cases hwi : w ∈ range W.inCollar
    · obtain ⟨p, rfl⟩ := hwi
      simp only [G, endsExtend_inCollar, endCorrection]
      simp [hA₀, ← Pi.zero_def]
    by_cases hwo : w ∈ range W.outCollar
    · obtain ⟨p, rfl⟩ := hwo
      simp only [G, endsExtend_outCollar, endCorrection]
      simp [hB₀, ← Pi.zero_def]
    simp [G, endsExtend_of_notMem hwi hwo]
  have hG₁ : ∀ w, G (1, w) = truncate R (ι₁ w) := fun w ↦ by
    by_cases hwi : w ∈ range W.inCollar
    · obtain ⟨p, rfl⟩ := hwi
      simp only [G, endsExtend_inCollar, endCorrection]
      simp [hA₁, ← Pi.zero_def]
    by_cases hwo : w ∈ range W.outCollar
    · obtain ⟨p, rfl⟩ := hwo
      simp only [G, endsExtend_outCollar, endCorrection]
      simp [hB₁, ← Pi.zero_def]
    simp [G, endsExtend_of_notMem hwi hwo]
  have htr : ∀ ι : W.carrier → (ℕ → ℝ) × ℝ, IsImmersedIn W R ι → Injective ι →
      Injective (truncate R ∘ ι) := fun ι hi hι v w hvw ↦ hι (by
    rw [← untruncate_truncate (hi.eq_zero v), ← untruncate_truncate (hi.eq_zero w)]
    exact congrArg (untruncate R) hvw)
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, a t * χ w = 0 → t = 0 ∨ t = 1 ∨ w ∈ U := by
    intro t ht w hw
    rcases mul_eq_zero.1 hw with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · exact .inl (le_antisymm (Real.smoothTransition.zero_iff_nonpos.1 h0) ht.1)
      · exact .inr (.inl (le_antisymm ht.2
          (by linarith [Real.smoothTransition.zero_iff_nonpos.1 h0])))
    · rcases (hχ0 w).1 h0 with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact .inr (.inr (hiU p (hp.trans ((min_le_left _ _).trans (min_le_left _ _)))))
      · exact .inr (.inr (hoU p (hp.trans ((min_le_left _ _).trans (min_le_right _ _)))))
  have hfun₀ : (fun w ↦ G (0, w)) = truncate R ∘ ι₀ := funext hG₀
  have hfun₁ : (fun w ↦ G (1, w)) = truncate R ∘ ι₁ := funext hG₁
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  obtain ⟨R', F, hF0, hFs, hFe, hFG, hFt⟩ := exists_separatedFamily hGs
    (K := Icc (0 : ℝ) 1) ha hχ
    (fun t ht v hv w hw hvw ↦ by
      rcases hzero t ht v hv with rfl | rfl | hvU
      · exact htr ι₀ hi₀ h.injective (hfun₀ ▸ hvw)
      · exact htr ι₁ hi₁ h'.injective (hfun₁ ▸ hvw)
      rcases hzero t ht w hw with rfl | rfl | hwU
      · exact htr ι₀ hi₀ h.injective (hfun₀ ▸ hvw)
      · exact htr ι₁ hi₁ h'.injective (hfun₁ ▸ hvw)
      exact (hUt t ht).1 hvU hwU hvw)
    (fun t ht w hw ↦ by
      rcases hzero t ht w hw with rfl | rfl | hwU
      · rw [hfun₀]
        exact hi₀.injective_mfderiv w
      · rw [hfun₁]
        exact hi₁.injective_mfderiv w
      exact (hUt t ht).2 w hwU)
  set Oi := W.inCollar '' {p | halfLineCoord p.2 < δ'}
  set Oo := W.outCollar '' {p | halfLineCoord p.2 < δ'}
  have hOi : IsOpen Oi := W.isOpenEmbedding_inCollar.isOpenMap _
    (isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd))
  have hOo : IsOpen Oo := W.isOpenEmbedding_outCollar.isOpenMap _
    (isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd))
  have hPc : Continuous fun q : ℝ × W.carrier ↦ (G q).2 - P q.1 :=
    (continuous_snd.comp hGs.continuous).sub (by fun_prop)
  have hQc : Continuous fun q : ℝ × W.carrier ↦ Q q.1 - (G q).2 :=
    (show Continuous fun q : ℝ × W.carrier ↦ Q q.1 by fun_prop).sub
      (continuous_snd.comp hGs.continuous)
  obtain ⟨εi, hεi, hεi'⟩ := exists_width hPc (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hOi.isClosed_compl.isCompact fun t ht w hw ↦
      (sub_nonneg.2 (htime t ht w).1.1).lt_of_ne' fun h0 ↦ by
        obtain ⟨x, hx⟩ := (htime t ht w).2.1 (sub_eq_zero.1 h0)
        exact hw ⟨(x, 0), by simpa using hδ', hx⟩
  obtain ⟨εo, hεo, hεo'⟩ := exists_width hQc (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hOo.isClosed_compl.isCompact fun t ht w hw ↦
      (sub_nonneg.2 (htime t ht w).1.2).lt_of_ne' fun h0 ↦ by
        obtain ⟨x, hx⟩ := (htime t ht w).2.2 (sub_eq_zero.1 h0).symm
        exact hw ⟨(x, 0), by simpa using hδ', hx⟩
  set ε := min (min εi εo) δ'
  have hεi₂ : ε ≤ εi := (min_le_left _ _).trans (min_le_left _ _)
  have hεo₂ : ε ≤ εo := (min_le_left _ _).trans (min_le_right _ _)
  have hεδ : ε ≤ δ' := min_le_right _ _
  have hFi : ∀ t p, halfLineCoord p.2 ≤ δ' →
      F t (W.inCollar p) = (A t p.1, P t + halfLineCoord p.2) := fun t p hp ↦ by
    rw [hFG t _ (mul_eq_zero_of_right _ ((hχ0 _).2 (.inl ⟨p, hp, rfl⟩))),
      hGi t p (hp.trans hδ'δ), one_mul]
    conv_rhs => rw [← untruncate_truncate (R := R)
      (q := (A t p.1, P t + halfLineCoord p.2)) (hAz t p.1)]
    rfl
  have hFo : ∀ t p, halfLineCoord p.2 ≤ δ' →
      F t (W.outCollar p) = (B t p.1, Q t - halfLineCoord p.2) := fun t p hp ↦ by
    rw [hFG t _ (mul_eq_zero_of_right _ ((hχ0 _).2 (.inr ⟨p, hp, rfl⟩))),
      hGo t p (hp.trans hδ'δ), neg_one_mul, ← sub_eq_add_neg]
    conv_rhs => rw [← untruncate_truncate (R := R)
      (q := (B t p.1, Q t - halfLineCoord p.2)) (hBz t p.1)]
    rfl
  refine ⟨fun s ↦ F (s 0), ε, ⟨R', fun s ↦ hF0 (s 0), ?_⟩, fun s hs ↦ ?_, fun s hs ↦ ?_,
    fun s hs ↦ ?_⟩
  · exact hFs.comp (((contDiff_apply ℝ ℝ (0 : Fin 1)).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  · funext w
    simp only [hs]
    rw [hFG 0 w (by simp [a]), hG₀, untruncate_truncate (hi₀.eq_zero w)]
  · funext w
    simp only [hs]
    rw [hFG 1 w (by simp [a]), hG₁, untruncate_truncate (hi₁.eq_zero w)]
  simp only
  generalize s 0 = t at hs ⊢
  exact
    { exists_immersed := ⟨R', (hFe t hs).1⟩
      injective := (hFe t hs).2
      pos := lt_min (lt_min hεi hεo) hδ'
      separated := by
        show P t + ε ≤ Q t - ε
        simp only [P, Q]
        rcases hs.1.lt_or_eq with h0 | h0
        · nlinarith [hs.2]
        · rw [← h0]
          linarith
      apply_in := fun x ↦ by simp [hFi t (x, 0) (by simpa using hδ'.le), P]
      apply_out := fun y ↦ by simp [hFo t (y, 0) (by simpa using hδ'.le), Q]
      time_mem := fun w ↦ by rw [hFt]; exact (htime t hs w).1
      product_in := fun x v hv ↦ by
        have hv' : halfLineCoord (halfLineMk (v - P t)) = v - P t := by
          simp [P, hv.1]
        refine ⟨W.inCollar (x, halfLineMk (v - P t)), ?_⟩
        rw [hFi t _ (by rw [hv']; simp only [P]; linarith [hv.2]), hv']
        simp
      product_out := fun y v hv ↦ by
        have hv' : halfLineCoord (halfLineMk (Q t - v)) = Q t - v := by
          simp [Q, hv.2]
        refine ⟨W.outCollar (y, halfLineMk (Q t - v)), ?_⟩
        rw [hFo t _ (by rw [hv']; simp only [Q]; linarith [hv.1]), hv']
        simp
      slice_in := fun w hw ↦ by
        rw [hFt] at hw
        have hwO : w ∈ Oi := by
          by_contra hwO
          have := hεi' t hs w hwO
          simp only [P] at this
          linarith
        obtain ⟨p, hp, rfl⟩ := hwO
        exact ⟨p.1, by rw [hFi t p (le_of_lt hp)]⟩
      slice_out := fun w hw ↦ by
        rw [hFt] at hw
        have hwO : w ∈ Oo := by
          by_contra hwO
          have := hεo' t hs w hwO
          simp only [Q] at this
          linarith
        obtain ⟨p, hp, rfl⟩ := hwO
        exact ⟨p.1, by rw [hFo t p (le_of_lt hp)]⟩
      straight_in := fun p hp ↦ hFi t p (by linarith)
      straight_out := fun p hp ↦ hFo t p (by linarith) }

end Canon.Bordism
