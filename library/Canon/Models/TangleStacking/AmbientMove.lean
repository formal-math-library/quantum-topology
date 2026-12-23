import Canon.Models.TangleStacking.JuxtapositionTangle

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A smooth map with injective differential, followed by a smooth map with a smooth left
inverse, has injective differential. -/
theorem injective_fderiv_comp_of_leftInverse {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGF : ∀ p, G (F p) = p)
    {g : E → ℝ × ℝ × ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {p : E}
    (hp : Function.Injective (fderiv ℝ g p)) : Function.Injective (fderiv ℝ (F ∘ g) p) := by
  rw [fderiv_comp p ((differentiable_of_top hF) _) ((differentiable_of_top hg) p),
    ContinuousLinearMap.coe_comp']
  exact (injective_fderiv_of_leftInverse ((differentiable_of_top hF) _)
    ((differentiable_of_top hG) _) hGF).comp hp

/-- An injective map that is the identity near the two planes fixes every point that it sends
near the planes. -/
theorem eq_of_near {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hinj : Function.Injective F) {ε : ℝ}
    (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p) (p : ℝ × ℝ × ℝ)
    (h : (F p).2.2 < ε ∨ 1 - ε < (F p).2.2) : F p = p :=
  hinj (hfix (F p) h)

variable (T : RibbonTangle Lab) (F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
  (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
  (hGF : ∀ p, G (F p) = p) (ε : ℝ) (hε : 0 < ε)
  (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p)

/-- The ribbon tangle `T` moved by `F`: the map `F ∘ T`, with the ends, components, labels and
slots of `T`. -/
def moveBy : RibbonTangle Lab where
  source := T.source
  target := T.target
  bands := T.bands
  annuli := T.annuli
  toFun := ⟨F ∘ T.toFun, hF.continuous.comp T.toFun.continuous⟩
  isEmbedding := ((hF.continuous.comp T.toFun.continuous).isClosedEmbedding
    ((Function.LeftInverse.injective hGF).comp T.isEmbedding.injective)).isEmbedding
  smooth_band b := by
    obtain ⟨g, hg, hgeq, hinj⟩ := T.smooth_band b
    exact ⟨F ∘ g, hF.comp hg, fun t s => by simp only [Function.comp_apply, hgeq]; rfl,
      fun t s => injective_fderiv_comp_of_leftInverse hF hG hGF hg (hinj t s)⟩
  smooth_annulus j := by
    obtain ⟨g, hg, hgeq, hinj⟩ := T.smooth_annulus j
    exact ⟨F ∘ g, hF.comp hg, fun θ s => by simp only [Function.comp_apply, hgeq]; rfl,
      fun θ s => injective_fderiv_comp_of_leftInverse hF hG hGF hg (hinj θ s)⟩
  label := T.label
  slot := T.slot
  slot_spec b e := by
    have hsp := T.slot_spec b e
    rcases hs : T.slot (b, e) with k | k
    · simp only [hs] at hsp ⊢
      refine ⟨hsp.1, fun s => ?_⟩
      show F (T.toFun _) = _
      rw [hsp.2 s]
      exact hfix _ (Or.inl (by simp only [ribbonEnd]; exact hε))
    · simp only [hs] at hsp ⊢
      refine ⟨hsp.1, fun s => ?_⟩
      show F (T.toFun _) = _
      rw [hsp.2 s]
      exact hfix _ (Or.inr (by simp only [ribbonEnd]; linarith))
  mem_Icc x := by
    show (F (T.toFun x)).2.2 ∈ Icc 0 1
    by_cases h : (F (T.toFun x)).2.2 < ε ∨ 1 - ε < (F (T.toFun x)).2.2
    · rw [eq_of_near (Function.LeftInverse.injective hGF) hfix _ h]
      exact T.mem_Icc x
    · push Not at h
      constructor <;> linarith [h.1, h.2]
  mem_Ioo x := by
    by_cases h : (F (T.toFun x)).2.2 < ε ∨ 1 - ε < (F (T.toFun x)).2.2
    · have he := eq_of_near (Function.LeftInverse.injective hGF) hfix _ h
      rcases T.mem_Ioo x with h' | h'
      · left
        show (F (T.toFun x)).2.2 ∈ Ioo 0 1
        rw [he]
        exact h'
      · exact Or.inr h'
    · push Not at h
      left
      show (F (T.toFun x)).2.2 ∈ Ioo 0 1
      constructor <;> linarith [h.1, h.2]
  straight := by
    obtain ⟨εT, hT⟩ := exists_straightAt T
    have hpos : 0 < min εT ε := lt_min hT.1 hε
    have hT' := hT.mono hpos (min_le_left _ _)
    refine ⟨min εT ε, hpos, fun b e t s hte => ?_, fun x hx => ?_⟩
    · have hb := hT'.2.1 b e t s hte
      have hle := min_le_right εT ε
      rcases hs : T.slot (b, e) with k | k
      · simp only [hs] at hb ⊢
        show F (T.toFun _) = _
        rw [hb]
        exact hfix _ (Or.inl (by simp only [ribbonEnd]; linarith))
      · simp only [hs] at hb ⊢
        show F (T.toFun _) = _
        rw [hb]
        exact hfix _ (Or.inr (by simp only [ribbonEnd]; linarith))
    · have hle := min_le_right εT ε
      have hx' : (F (T.toFun x)).2.2 < min εT ε ∨ 1 - min εT ε < (F (T.toFun x)).2.2 := hx
      have hnear : (F (T.toFun x)).2.2 < ε ∨ 1 - ε < (F (T.toFun x)).2.2 := by
        rcases hx' with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have he := eq_of_near (Function.LeftInverse.injective hGF) hfix _ hnear
      rw [he] at hx'
      exact hT'.2.2 x hx'

/-- The moved tangle is `F` applied to `T`. -/
theorem moveBy_toFun (x) : (moveBy T F G hF hG hGF ε hε hfix).toFun x = F (T.toFun x) := rfl

/-- A tangle moved by the time-one map of an isotopy (smooth, a diffeomorphism at every time,
the identity at time zero and near the two planes) is isotopic to it. -/
theorem isotopic_moveBy (φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hinv : ∀ t : ℝ, ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ p, ψ (φ (t, p)) = p) ∧ ∀ p, φ (t, ψ p) = p)
    (h0 : ∀ p, φ (0, p) = p)
    (hfixφ : ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p.2.2 < ε ∨ 1 - ε < p.2.2 → φ (t, p) = p)
    (h1 : ∀ p, φ (1, p) = F p) :
    T.Isotopic (moveBy T F G hF hG hGF ε hε hfix) := by
  refine ⟨rfl, rfl, φ, Equiv.refl _, Equiv.refl _, fun _ => Homeomorph.refl _,
    fun _ => Homeomorph.refl _, hφ, hinv, h0, ⟨ε, hε, hfixφ⟩, fun c => ?_, fun b p => ?_,
    fun j p => ?_, fun j => ⟨fun z => rfl, ⟨ContinuousMap.fst, fun θ s => rfl, fun s => ?_⟩⟩⟩
  · cases c <;> rfl
  · exact h1 _
  · exact h1 _
  · exact (zero_add _).symm

end TangleStacking
