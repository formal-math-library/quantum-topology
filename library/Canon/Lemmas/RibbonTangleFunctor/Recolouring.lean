import Canon.Lemmas.RibbonTangleFunctor.ElementaryTangles

/-!
# Ribbon tangles with other colours

A map of colours gives each component of a ribbon tangle a new colour. This keeps isotopies,
products and tensor products, and if the map is one-to-one, no new isotopies arise.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.recolour`: the tangle with the new colours.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.recolour_isotopic_iff`: isotopies.
* `ComparisonTheorems.RibbonTangleFunctor.isStacking_recolour`,
  `ComparisonTheorems.RibbonTangleFunctor.isJuxtaposition_recolour`: products and tensor products.
-/

open Set Topology unitInterval RibbonTangle

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe w w'

variable {Lab : Type w} {Lab' : Type w'} (f : Lab → Lab')

/-- The letter with the new colour and the same direction. -/
def recolourLetter (x : Lab × Bool) : Lab' × Bool := (f x.1, x.2)

/-- Every component of `K` with a new colour: the colour `a` becomes `f a`. -/
def recolour (K : RibbonTangle Lab) : RibbonTangle Lab' where
  source := K.source.map (recolourLetter f)
  target := K.target.map (recolourLetter f)
  bands := K.bands
  annuli := K.annuli
  toFun := K.toFun
  isEmbedding := K.isEmbedding
  smooth_band := K.smooth_band
  smooth_annulus := K.smooth_annulus
  label := f ∘ K.label
  slot := K.slot.trans
    ((finCongr (List.length_map ..).symm).sumCongr (finCongr (List.length_map ..).symm))
  slot_spec b e := by
    have h := K.slot_spec b e
    simp only [Equiv.trans_apply]
    rcases hk : K.slot (b, e) with k | k <;> rw [hk] at h <;>
      exact ⟨by simpa [recolourLetter] using congrArg (recolourLetter f) h.1, h.2⟩
  mem_Icc := K.mem_Icc
  mem_Ioo := K.mem_Ioo
  straight := by
    obtain ⟨δ, hδ, h₁, h₂⟩ := K.straight
    refine ⟨δ, hδ, fun b e t s ht => ?_, h₂⟩
    have h := h₁ b e t s ht
    simp only [Equiv.trans_apply]
    rcases hk : K.slot (b, e) with k | k <;> rw [hk] at h <;> exact h

variable {f}

/-- Isotopic tangles stay isotopic with new colours. -/
theorem recolour_isotopic {K K' : RibbonTangle Lab} (h : K.Isotopic K') :
    (recolour f K).Isotopic (recolour f K') := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, hfix, hl, h⟩ := h
  exact ⟨congrArg (List.map _) hs, congrArg (List.map _) ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, hfix,
    fun c => congrArg f (hl c), h⟩

/-- **New colours that tell the old ones apart make no new isotopies.** -/
theorem recolour_isotopic_iff (hf : Function.Injective f) {K K' : RibbonTangle Lab} :
    (recolour f K).Isotopic (recolour f K') ↔ K.Isotopic K' := by
  refine ⟨fun h => ?_, recolour_isotopic⟩
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, hfix, hl, h⟩ := h
  have hf' : Function.Injective (recolourLetter f) := fun x y h =>
    Prod.ext (hf (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  exact ⟨List.map_injective_iff.2 hf' hs, List.map_injective_iff.2 hf' ht, φ, eb, ea, ρb, ρa, hφ,
    hinv, h0, hfix, fun c => hf (hl c), h⟩

/-! ### Products -/

variable (f) in
/-- A path with a new colour. -/
def recolourFlag (q : (I → ℝ × ℝ × ℝ) × Lab) : (I → ℝ × ℝ × ℝ) × Lab' := (q.1, f q.2)

/-- The coloured forward paths of a tangle with new colours are those of the tangle, with the new
colours. -/
theorem iUnion_flagsOf_recolour (K : RibbonTangle Lab) :
    ⋃ c, (recolour f K).flagsOf c = recolourFlag f '' ⋃ c, K.flagsOf c := by
  rw [image_iUnion]
  refine iUnion_congr fun c => Set.ext fun q => ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, rfl⟩

/-- A tangle with new colours is assembled from the paths with the new colours. -/
theorem isAssembledFrom_recolour {K : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h : K.IsAssembledFrom F) : (recolour f K).IsAssembledFrom (recolourFlag f '' F) := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨by rw [iUnion_flagsOf_recolour]; exact image_mono h₁, fun q hq => ?_⟩
  rw [iUnion_flagsOf_recolour] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  obtain ⟨n, u, hu, h0, h1, h⟩ := h₂ q hq
  exact ⟨n, u, hu, h0, h1, fun i => ⟨_, h i, rfl⟩⟩

/-- A path with a new colour moved by a map of space. -/
theorem image_flagMap_recolour (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : RibbonTangle Lab) :
    flagMap g '' ⋃ c, (recolour f K).flagsOf c =
      recolourFlag f '' (flagMap g '' ⋃ c, K.flagsOf c) := by
  rw [iUnion_flagsOf_recolour, image_image, image_image]
  rfl

/-- **The product of tangles with new colours is the product with the new colours.** -/
theorem isStacking_recolour {K₁ K₂ K : RibbonTangle Lab} (h : IsStacking K₁ K₂ K) :
    IsStacking (recolour f K₁) (recolour f K₂) (recolour f K) := by
  have := isAssembledFrom_recolour (f := f) h
  rwa [image_union, ← image_flagMap_recolour, ← image_flagMap_recolour] at this

/-- **The tensor product of tangles with new colours is their tensor product with the new
colours.** -/
theorem isJuxtaposition_recolour {K₁ K₂ K : RibbonTangle Lab} (h : IsJuxtaposition K₁ K₂ K) :
    IsJuxtaposition (recolour f K₁) (recolour f K₂) (recolour f K) := by
  obtain ⟨f₁, f₂, g, hf₁, hf₂, hd₁, hd₂, hg₁, hg₂, h⟩ := h
  refine ⟨f₁, f₂, g, hf₁, hf₂, hd₁, hd₂, hg₁, hg₂, ?_⟩
  have := isAssembledFrom_recolour (f := f) h
  rwa [image_union, ← image_flagMap_recolour, ← image_flagMap_recolour] at this

/-! ### Elementary tangles -/

/-- A tangle with new colours is drawn by the same strips. -/
theorem IsDrawnBy.recolour {K : RibbonTangle Lab} {s t : List (Lab × Bool)} {n : ℕ}
    {g : Fin n → I × I → ℝ × ℝ × ℝ} (h : IsDrawnBy K s t g) :
    IsDrawnBy (recolour f K) (s.map (recolourLetter f)) (t.map (recolourLetter f)) g := by
  obtain ⟨rfl, rfl, h⟩ := h
  exact ⟨rfl, rfl, h⟩

end ComparisonTheorems.RibbonTangleFunctor

end
