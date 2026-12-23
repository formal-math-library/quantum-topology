import Canon.Models.TangleStacking.StackIsotopy

open Set Topology RibbonTangle
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

variable {Lab : Type w}

/-- A stacking, written with the two squeezes. -/
theorem isStacking_iff {T₁ T₂ T : RibbonTangle Lab} :
    T₁.IsStacking T₂ T ↔ T.IsAssembledFrom ((flagMap lowSq '' ⋃ c, T₁.flagsOf c) ∪
      (flagMap upSq '' ⋃ c, T₂.flagsOf c)) := Iff.rfl

section Move

variable (T : RibbonTangle Lab) (F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
  (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
  (hGF : ∀ p, G (F p) = p) (ε : ℝ) (hε : 0 < ε)
  (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p)

/-- The flags of a moved tangle are its flags carried by the map. -/
theorem flagsOf_moveBy (c : Fin T.bands ⊕ Fin T.annuli) :
    (moveBy T F G hF hG hGF ε hε hfix).flagsOf c = flagMap F '' T.flagsOf c := by
  ext q
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨(T.toFun ∘ γ, T.label c), ⟨γ, hγ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, rfl⟩

/-- All flags of a moved tangle are its flags carried by the map. -/
theorem iUnion_flagsOf_moveBy :
    ⋃ c, (moveBy T F G hF hG hGF ε hε hfix).flagsOf c = flagMap F '' ⋃ c, T.flagsOf c := by
  rw [image_iUnion]
  exact iUnion_congr fun c => flagsOf_moveBy T F G hF hG hGF ε hε hfix c

/-- A tangle assembled from `F₀`, moved by `F`, is assembled from `F₀` carried by `F`. -/
theorem isAssembledFrom_moveBy {F₀ : Set ((I → ℝ × ℝ × ℝ) × Lab)} (h : T.IsAssembledFrom F₀) :
    (moveBy T F G hF hG hGF ε hε hfix).IsAssembledFrom (flagMap F '' F₀) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [iUnion_flagsOf_moveBy]
    exact ⟨q, h.1 hq, rfl⟩
  · intro q hq
    rw [iUnion_flagsOf_moveBy] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    obtain ⟨n, u, hu, h0, h1, hp⟩ := h.2 q₀ hq₀
    exact ⟨n, u, hu, h0, h1, fun i => ⟨_, hp i, rfl⟩⟩

end Move

/-- **A moved stacking is a stacking of the moved factors.** If `F` acts on the lower half as
`F₁` and on the upper half as `F₂` (read through the squeezes, on heights in `[0, 1]`), a
stacking of `T₁` and `T₂` moved by `F` is a stacking of `T₁` moved by `F₁` and `T₂` moved by
`F₂`. -/
theorem isStacking_moveBy {T₁ T₂ T : RibbonTangle Lab} (h : T₁.IsStacking T₂ T)
    (F₁ G₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hF₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁)
    (hG₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G₁) (hGF₁ : ∀ p, G₁ (F₁ p) = p) (ε₁ : ℝ)
    (hε₁ : 0 < ε₁) (hfix₁ : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε₁ ∨ 1 - ε₁ < p.2.2 → F₁ p = p)
    (F₂ G₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hF₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₂)
    (hG₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G₂) (hGF₂ : ∀ p, G₂ (F₂ p) = p) (ε₂ : ℝ)
    (hε₂ : 0 < ε₂) (hfix₂ : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε₂ ∨ 1 - ε₂ < p.2.2 → F₂ p = p)
    (F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGF : ∀ p, G (F p) = p) (ε : ℝ)
    (hε : 0 < ε) (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p)
    (hlow : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc 0 1 → F (lowSq p) = lowSq (F₁ p))
    (hup : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc 0 1 → F (upSq p) = upSq (F₂ p)) :
    (moveBy T₁ F₁ G₁ hF₁ hG₁ hGF₁ ε₁ hε₁ hfix₁).IsStacking
      (moveBy T₂ F₂ G₂ hF₂ hG₂ hGF₂ ε₂ hε₂ hfix₂) (moveBy T F G hF hG hGF ε hε hfix) := by
  rw [isStacking_iff] at h ⊢
  have hm := isAssembledFrom_moveBy T F G hF hG hGF ε hε hfix h
  rw [image_union, image_image, image_image] at hm
  rw [iUnion_flagsOf_moveBy, iUnion_flagsOf_moveBy, image_image, image_image]
  have e1 : (fun q => flagMap F (flagMap lowSq q)) '' ⋃ c, T₁.flagsOf c =
      (fun q => flagMap lowSq (flagMap F₁ q)) '' ⋃ c, T₁.flagsOf c := by
    apply image_congr
    intro q hq
    obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq
    exact Prod.ext (funext fun u => hlow _ (T₁.mem_Icc _)) rfl
  have e2 : (fun q => flagMap F (flagMap upSq q)) '' ⋃ c, T₂.flagsOf c =
      (fun q => flagMap upSq (flagMap F₂ q)) '' ⋃ c, T₂.flagsOf c := by
    apply image_congr
    intro q hq
    obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq
    exact Prod.ext (funext fun u => hup _ (T₂.mem_Icc _)) rfl
  rw [e1, e2] at hm
  exact hm

end TangleStacking
