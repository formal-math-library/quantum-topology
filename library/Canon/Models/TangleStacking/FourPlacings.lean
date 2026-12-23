import Canon.Models.TangleStacking.SeamBlend

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Place by the horizontal map `a` and squeeze into the lower half. -/
def lowPlace (a : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (a (p.1, p.2.2), p.2.1, p.2.2 / 2)

/-- Place by the horizontal map `a` and squeeze into the upper half. -/
def highPlace (a : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a (p.1, p.2.2), p.2.1, (1 + p.2.2) / 2)

/-- Moving flags twice is moving them by the composite. -/
theorem image_flagMap_flagMap (m m' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (S : Set ((I → ℝ × ℝ × ℝ) × Lab)) :
    flagMap m '' (flagMap m' '' S) = flagMap (fun p => m (m' p)) '' S := by
  rw [image_image]
  rfl

/-- A stacking of two juxtapositions is assembled from the four placings of the factors. -/
theorem isAssembledFrom_of_isStacking_juxt {A B A' B' AB A'B' L : RibbonTangle Lab}
    {f₁ f₂ f₁' f₂' : ℝ × ℝ → ℝ}
    (hAB : AB.IsAssembledFrom ((flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A.flagsOf c) ∪ (flagMap (fun p => (f₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B.flagsOf c)))
    (hA'B' : A'B'.IsAssembledFrom ((flagMap (fun p => (f₁' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A'.flagsOf c) ∪ (flagMap (fun p => (f₂' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B'.flagsOf c)))
    (hL : AB.IsStacking A'B' L) :
    L.IsAssembledFrom (((flagMap (lowPlace f₁) '' ⋃ c, A.flagsOf c) ∪
      (flagMap (lowPlace f₂) '' ⋃ c, B.flagsOf c)) ∪
      ((flagMap (highPlace f₁') '' ⋃ c, A'.flagsOf c) ∪
      (flagMap (highPlace f₂') '' ⋃ c, B'.flagsOf c))) := by
  have h1 := IsAssembledFrom.trans_union hAB hL
  rw [union_comm] at h1
  have h2 := IsAssembledFrom.trans_union hA'B' h1
  rw [union_comm, image_union, image_union, image_flagMap_flagMap, image_flagMap_flagMap,
    image_flagMap_flagMap, image_flagMap_flagMap] at h2
  exact h2

/-- A juxtaposition of two stackings is assembled from the four placings of the factors. -/
theorem isAssembledFrom_of_isJuxt_stack {A B A' B' AA' BB' R : RibbonTangle Lab}
    {F₁ F₂ : ℝ × ℝ → ℝ}
    (hAA' : A.IsStacking A' AA') (hBB' : B.IsStacking B' BB')
    (hR : R.IsAssembledFrom ((flagMap (fun p => (F₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, AA'.flagsOf c) ∪ (flagMap (fun p => (F₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, BB'.flagsOf c))) :
    R.IsAssembledFrom (((flagMap (lowPlace fun q => F₁ (q.1, q.2 / 2)) '' ⋃ c, A.flagsOf c) ∪
      (flagMap (lowPlace fun q => F₂ (q.1, q.2 / 2)) '' ⋃ c, B.flagsOf c)) ∪
      ((flagMap (highPlace fun q => F₁ (q.1, (1 + q.2) / 2)) '' ⋃ c, A'.flagsOf c) ∪
      (flagMap (highPlace fun q => F₂ (q.1, (1 + q.2) / 2)) '' ⋃ c, B'.flagsOf c))) := by
  have h1 := IsAssembledFrom.trans_union hAA' hR
  rw [union_comm] at h1
  have h2 := IsAssembledFrom.trans_union hBB' h1
  rw [image_union, image_union, image_flagMap_flagMap, image_flagMap_flagMap,
    image_flagMap_flagMap, image_flagMap_flagMap] at h2
  have hset : ∀ S₁ S₂ S₃ S₄ : Set ((I → ℝ × ℝ × ℝ) × Lab),
      (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) = (S₃ ∪ S₁) ∪ (S₄ ∪ S₂) := fun S₁ S₂ S₃ S₄ => by
    ext z
    simp only [mem_union]
    tauto
  rw [hset] at h2
  exact h2

end TangleStacking
