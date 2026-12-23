/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Lemmas.Skein.Wall.ThinIsotopy
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.Wall.ConvexFraming
import Canon.Lemmas.Skein.Wall.TwistImplant

/-!
# Germs of tangles with isotopic thin bands

Two germs of tangles with the same numbers of components have *isotopic thin bands*
(`Skein.KRel.ThinIsotopic`) if the stated tangles swept out by their thin bands, of every small
width and with the same states at the ends, are isotopic.  This is the relation
`Skein.KRel.ThinWallEquiv` without a wall.  The two ends of a smooth family of germs of tangles
are related in this way, and so are two framings of the same cores in the same class; a family
of germs given in a fibre chart and implanted along a window of a core
(`Skein.KRel.exists_implant_germ_family`) relates the germs which are its two ends on the
window.

## Main definitions and results

* `Skein.KRel.ThinIsotopic I X L c c' a a'`: the relation.
* `Skein.KRel.ThinIsotopic.trans`: it is transitive through germs of tangles.
* `Skein.KRel.thinIsotopic_of_eq_near`: germs which agree near their cores.
* `Skein.KRel.IsTangleGermFamily.thinIsotopic`, `Skein.KRel.FramingHomotopic.thinIsotopic`:
  the two ends of a family of germs; two framings in the same class.
* `Skein.KRel.exists_thinIsotopic_of_implant_stage`: a stage of an implanted family, starting
  at the given germ; stages chain.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {n m : ℕ}

variable (I X L) in
/-- The germs `(c, a)` and `(c', a')` have *isotopic thin bands*: the stated tangles swept out
by their thin bands, of every small width and with the same states at the ends, are isotopic. -/
def ThinIsotopic (c c' : Fin n → ℝ × ℝ → S × ℝ) (a a' : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ →
    ∀ (σ : Fin m → Bool → L) (T T' : StatedTangle I X L),
      T.1 = (bandSystemSet (thinBand w c) (thinBand w a), bandEnds (thinBand w a) σ) →
      T'.1 = (bandSystemSet (thinBand w c') (thinBand w a'), bandEnds (thinBand w a') σ) →
      T.IsotopicB T'

variable {c c' c'' : Fin n → ℝ × ℝ → S × ℝ} {a a' a'' : Fin m → ℝ × ℝ → S × ℝ}

/-- Germs which agree near their cores have isotopic thin bands: for small widths the thin
bands sweep out the same stated tangles. -/
theorem thinIsotopic_of_eq_near {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t, |t| ≤ τ →
      Sum.elim c' a' k (s, t) = Sum.elim c a k (s, t)) :
    ThinIsotopic I X L c c' a a' := by
  refine ⟨τ, hτ, fun w hw hwτ σ T T' hT hT' => ?_⟩
  have hTT' : T = T' :=
    Subtype.ext (hT.trans ((thinBand_sets_congr hw hwτ h σ).symm.trans hT'.symm))
  rw [hTT']
  exact StatedTangle.IsotopicB.refl T'

variable [IsManifold I ∞ S] [T2Space S]

/-- The relation is transitive through a germ of a tangle: its thin bands of small widths are
tangles. -/
theorem ThinIsotopic.trans (h : ThinIsotopic I X L c c' a a') (hg : IsTangleGerm I X c' a')
    (h' : ThinIsotopic I X L c' c'' a' a'') : ThinIsotopic I X L c c'' a a'' := by
  obtain ⟨w₀, hw₀, h⟩ := h
  obtain ⟨w₁, hw₁, h'⟩ := h'
  obtain ⟨ε, hε, hT⟩ := hg.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  have hT := hT 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨min (min w₀ w₁) ε, lt_min (lt_min hw₀ hw₁) hε, fun w hw hww σ T T' hT₀ hT₁ => ?_⟩
  have hw0 : w ≤ w₀ := hww.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw1 : w ≤ w₁ := hww.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwε : w ≤ ε := hww.trans (min_le_right _ _)
  exact (h w hw hw0 σ T (StatedTangle.ofParam (hT w hw hwε) σ) hT₀ rfl).trans
    (h' w hw hw1 σ _ T' rfl hT₁)

/-- **The two ends of a family of germs of tangles have isotopic thin bands.** -/
theorem IsTangleGermFamily.thinIsotopic {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGermFamily I X C A) :
    ThinIsotopic I X L (C 0) (C 1) (A 0) (A 1) := by
  obtain ⟨ε, hε, hT⟩ := h.exists_pos_forall_isTangleParam_thinBand
  exact ⟨ε, hε, fun w hw hwε σ T T' hT₀ hT₁ =>
    isotopicB_of_thinBand_family (wd := fun _ => w) h.contMDiff h.contMDiffOn contDiff_const
      (fun u hu => hT u hu w hw hwε) σ hT₀ hT₁⟩

/-- Two framings of the same cores in the same class have isotopic thin bands. -/
theorem FramingHomotopic.thinIsotopic (h : FramingHomotopic I X c c' a a') :
    ThinIsotopic I X L c c' a a' := by
  obtain ⟨C, A, hfam, rfl, rfl, rfl, rfl, -⟩ := h
  exact hfam.thinIsotopic

/-! ### Germs which differ along a window of one core -/

section Implant

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- **A stage of an implanted family.**  Let the germ of a tangle `(c, a)` be `ψ ∘ M 0` along a
window of the component `k₀`, in a fibre chart `ψ` with true heights, let `Q` be a set of the
chart which contains no other point of the cores, and let `M u` be a family of maps as in
`Skein.KRel.exists_implant_germ_family`, stationary off the inner window.  Then there is a germ
of a tangle which is `ψ ∘ M 1` along the window, near the core, and `(c, a)` off the inner
window, whose thin bands are isotopic to those of `(c, a)`; and `Q` contains no other point of
its cores.  Stages chain: the new germ is the base of the next family. -/
theorem exists_thinIsotopic_of_implant_stage (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {s₀ ℓ x₁ x₂ y₁ y₂ τ : ℝ} (hℓ : 0 < ℓ)
    (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ) (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    {M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hM : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => M q.1 q.2)
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ → Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ (M 0 (x, t)))
    {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    (hMstd : ∀ u x t, x ∉ Ioo y₁ y₂ → M u (x, t) = M 0 (x, t))
    (hMimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂, Injective (fderiv ℝ (M u) (x, 0)))
    (hMinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => M u (x, 0)) (Icc x₁ x₂))
    (hMbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, M u (x, 0) ∈ Q) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGerm I X c' a' ∧ EqOffArc c' c a' a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
      (∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ / 3 →
        Sum.elim c' a' k₀ (s₀ + ℓ * x, t) = ψ (M 1 (x, t))) ∧
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c' a' k s ∈ ψ '' Q →
        ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x)) ∧
      ThinIsotopic I X L c c' a a' := by
  have hM₀ : ContDiff ℝ ∞ (M 0) := hM.comp (contDiff_prodMk_right (0 : ℝ))
  obtain ⟨C, A, hG, hoff, hform, hconst⟩ := exists_implant_germ_family hψ hg hℓ hlt hτ hy hwin
    hM₀ hstd hfree hM hMstd hMimm hMinj hMbox
  obtain ⟨hC0, hA0⟩ := hconst 0 fun _ _ => rfl
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hiso : ThinIsotopic I X L (C 0) (C 1) (A 0) (A 1) := hG.thinIsotopic
  rw [hC0, hA0] at hiso
  refine ⟨C 1, A 1, hG.isTangleGerm h11, hoff 1, hform 1, fun k s hs hmem => ?_, hiso⟩
  by_cases hin : ∃ s' ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂), SameParam k k₀ s s'
  · obtain ⟨s', hs', hp⟩ := hin
    refine ⟨(s' - s₀) / ℓ, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hℓ]
      nlinarith [hs'.1, hy.1]
    · rw [div_le_iff₀ hℓ]
      nlinarith [hs'.2, hy.2.2]
    · have hs'' : s₀ + ℓ * ((s' - s₀) / ℓ) = s' := by
        field_simp
        ring
      rwa [hs'']
  · refine hfree k s hs ?_
    have hcore : ∀ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
        core c' a' k s = Sum.elim c' a' k (s, 0) := fun c' a' => by
      rcases k with i | j <;> rfl
    rw [hcore] at hmem ⊢
    rwa [← hoff 1 k s hs hin 0]

end Implant

end Skein.KRel
