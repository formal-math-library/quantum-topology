import Canon.Models.TangleStacking.CompactSupportRelation
import Canon.Models.TangleStacking.AmbientMove
import Canon.Models.TangleStacking.ImageIsotopy

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A tangle moved by the time-one map of an isotopy with compact support (smooth, a
diffeomorphism at every time, the identity at time zero, near the two planes and outside a compact
set) is isotopic to it through that isotopy. -/
theorem isotopicCS_moveBy (T : RibbonTangle Lab) (F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGF : ∀ p, G (F p) = p) (ε : ℝ) (hε : 0 < ε)
    (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p)
    (φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hinv : ∀ t : ℝ, ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ p, ψ (φ (t, p)) = p) ∧ ∀ p, φ (t, ψ p) = p)
    (h0 : ∀ p, φ (0, p) = p)
    (hfixφ : ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p.2.2 < ε ∨ 1 - ε < p.2.2 → φ (t, p) = p)
    (h1 : ∀ p, φ (1, p) = F p) (hcs : IsotopyHasCompactSupport φ) :
    IsotopicCS T (moveBy T F G hF hG hGF ε hε hfix) := by
  refine ⟨rfl, rfl, φ, Equiv.refl _, Equiv.refl _, fun _ => Homeomorph.refl _,
    fun _ => Homeomorph.refl _, hφ, hinv, h0, ⟨ε, hε, hfixφ⟩, fun c => ?_, fun b p => ?_,
    fun j p => ?_, fun j => ⟨fun z => rfl, ⟨ContinuousMap.fst, fun θ s => rfl, fun s => ?_⟩⟩,
    hcs⟩
  · cases c <;> rfl
  · exact h1 _
  · exact h1 _
  · exact (zero_add _).symm

/-- Two tangles with the same ends and the same points are isotopic through the constant isotopy
(whose support is empty), when corresponding components carry the same label and each annulus
reparametrisation carries forward paths piecewise to forward paths. -/
theorem isotopicCS_of_range_eq {T T' : RibbonTangle Lab} (hs : T.source = T'.source)
    (ht : T.target = T'.target) (hK : range T.toFun = range T'.toFun)
    (hlab : ∀ c, T'.label (Sum.map (bandEquiv hK) (annulusEquiv hK) c) = T.label c)
    (hpw : ∀ (j : Fin T.annuli) (ρ : Circle × I ≃ₜ Circle × I),
      (∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (annulusEquiv hK j, ρ q))) →
        PiecewiseForward ρ) :
    IsotopicCS T T' := by
  have hρb : ∀ b : Fin T.bands, ∃ ρ : I × I ≃ₜ I × I,
      ∀ p, T.toFun (.inl (b, p)) = T'.toFun (.inl (bandEquiv hK b, ρ p)) := fun b => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Continuous fun p : I × I => S.toFun (.inl (c, p)) := fun S c =>
      S.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Function.Injective fun p : I × I => S.toFun (.inl (c, p)) := fun S c p p' hpp => by
      have := S.isEmbedding.injective hpp
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T b) (hi T b) (hc T' _) (hi T' _)
      (compImage_bandEquiv hK b)
  have hρa : ∀ j : Fin T.annuli, ∃ ρ : Circle × I ≃ₜ Circle × I,
      ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (annulusEquiv hK j, ρ q)) := fun j => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Continuous fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c =>
      S.toFun.continuous.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Function.Injective fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c q q' hqq => by
      have := S.isEmbedding.injective hqq
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T j) (hi T j) (hc T' _) (hi T' _)
      (compImage_annulusEquiv hK j)
  choose ρb hb using hρb
  choose ρa ha using hρa
  exact ⟨hs, ht, Prod.snd, bandEquiv hK, annulusEquiv hK, ρb, ρa, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, hlab, fun b p => (hb b p).symm ▸ rfl,
    fun j q => (ha j q).symm ▸ rfl, fun j => (hpw j (ρa j) (ha j)).annulus_clause,
    ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩⟩

/-- Two tangles with the same ends and the same points are isotopic through the constant isotopy
(whose support is empty), when corresponding components carry the same label and each annulus
reparametrisation keeps the side `s = 0` and turns once (it need not carry forward paths to
forward paths). -/
theorem isotopicCS_of_range_eq_of_side {T T' : RibbonTangle Lab} (hs : T.source = T'.source)
    (ht : T.target = T'.target) (hK : range T.toFun = range T'.toFun)
    (hlab : ∀ c, T'.label (Sum.map (bandEquiv hK) (annulusEquiv hK) c) = T.label c)
    (hside : ∀ (j : Fin T.annuli) (ρ : Circle × I ≃ₜ Circle × I),
      (∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (annulusEquiv hK j, ρ q))) →
        (∀ z, (ρ (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
          (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
          ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) :
    IsotopicCS T T' := by
  have hρb : ∀ b : Fin T.bands, ∃ ρ : I × I ≃ₜ I × I,
      ∀ p, T.toFun (.inl (b, p)) = T'.toFun (.inl (bandEquiv hK b, ρ p)) := fun b => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Continuous fun p : I × I => S.toFun (.inl (c, p)) := fun S c =>
      S.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Function.Injective fun p : I × I => S.toFun (.inl (c, p)) := fun S c p p' hpp => by
      have := S.isEmbedding.injective hpp
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T b) (hi T b) (hc T' _) (hi T' _)
      (compImage_bandEquiv hK b)
  have hρa : ∀ j : Fin T.annuli, ∃ ρ : Circle × I ≃ₜ Circle × I,
      ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (annulusEquiv hK j, ρ q)) := fun j => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Continuous fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c =>
      S.toFun.continuous.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Function.Injective fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c q q' hqq => by
      have := S.isEmbedding.injective hqq
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T j) (hi T j) (hc T' _) (hi T' _)
      (compImage_annulusEquiv hK j)
  choose ρb hb using hρb
  choose ρa ha using hρa
  exact ⟨hs, ht, Prod.snd, bandEquiv hK, annulusEquiv hK, ρb, ρa, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, hlab, fun b p => (hb b p).symm ▸ rfl,
    fun j q => (ha j q).symm ▸ rfl, fun j => hside j (ρa j) (ha j),
    ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩⟩

/-- An isotopy with compact support between `T` and `T'`, conjugated by a diffeomorphism `F` of
`ℝ³` (smooth inverse `G` on both sides) that is the identity near the two planes, is an isotopy
with compact support between `T` and `T'` moved by `F`: it is `t ↦ F ∘ φ_t ∘ G`, with support
the image under `F` of the support of `φ`. -/
theorem IsotopicCS.moveBy {T T' : RibbonTangle Lab} (h : IsotopicCS T T')
    (F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGF : ∀ p, G (F p) = p) (hFG : ∀ p, F (G p) = p) (ε : ℝ) (hε : 0 < ε)
    (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p) :
    IsotopicCS (moveBy T F G hF hG hGF ε hε hfix) (moveBy T' F G hF hG hGF ε hε hfix) := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, ⟨ε', hε', hfix'⟩, hl, hb, ha, hρ,
    ⟨K, hK, hKfix⟩⟩ := h
  have hGfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → G p = p := fun p hp => by
    have := hGF p
    rwa [hfix p hp] at this
  refine ⟨hs, ht, fun q => F (φ (q.1, G q.2)), eb, ea, ρb, ρa,
    hF.comp (hφ.comp (contDiff_fst.prodMk (hG.comp contDiff_snd))), fun t => ?_,
    fun p => ?_, ⟨min ε ε', lt_min hε hε', fun t p hp => ?_⟩, hl, fun b p => ?_,
    fun j p => ?_, hρ, ⟨F '' K, hK.image hF.continuous, fun t p hp => ?_⟩⟩
  · obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hinv t
    refine ⟨fun q => F (ψ (G q)), hF.comp (hψ.comp hG), fun p => ?_, fun p => ?_⟩
    · simp only [hGF, hψ1, hFG]
    · simp only [hGF, hψ2, hFG]
  · show F (φ (0, G p)) = p
    rw [h0, hFG]
  · have hp1 : p.2.2 < ε ∨ 1 - ε < p.2.2 := by
      rcases hp with hp | hp
      · exact Or.inl (lt_of_lt_of_le hp (min_le_left _ _))
      · exact Or.inr (lt_of_le_of_lt (by linarith [min_le_left ε ε']) hp)
    have hp2 : p.2.2 < ε' ∨ 1 - ε' < p.2.2 := by
      rcases hp with hp | hp
      · exact Or.inl (lt_of_lt_of_le hp (min_le_right _ _))
      · exact Or.inr (lt_of_le_of_lt (by linarith [min_le_right ε ε']) hp)
    show F (φ (t, G p)) = p
    rw [hGfix p hp1, hfix' t p hp2, hfix p hp1]
  · show F (φ (1, G (F (T.toFun (.inl (b, p)))))) = F (T'.toFun (.inl (eb b, ρb b p)))
    rw [hGF]
    exact congrArg F (hb b p)
  · show F (φ (1, G (F (T.toFun (.inr (j, p)))))) = F (T'.toFun (.inr (ea j, ρa j p)))
    rw [hGF]
    exact congrArg F (ha j p)
  · show F (φ (t, G p)) = p
    have hGK : G p ∉ K := fun hm => hp ⟨G p, hm, hFG p⟩
    rw [hKfix t (G p) hGK, hFG]

end TangleStacking
