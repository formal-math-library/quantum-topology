import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy

/-!
# Sections descend along a base change of a deformation retraction

Let `r : B ⟶ K` be a map over `T` with a section `s` over `T` such that `r ≫ s` is homotopic to the
identity over `T`.  Then the same holds after base change along a map `D ⟶ T`, and so coCartesian
sections over a base over which `D` lies descend along the base change of `r`.

## Main results

* `SatakeTheory.descends_of_isPullback`
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {S Y B K T D B' K' : SSet.{w}} [Quasicategory S] {q : Y ⟶ S} {f : B ⟶ T} {g : K ⟶ T}
  {t : D ⟶ T} {b : B' ⟶ B} {b' : B' ⟶ D} {c : K' ⟶ K} {c' : K' ⟶ D} {r : B ⟶ K} {s : K ⟶ B}
  {r' : B' ⟶ K'}

/-- **Sections descend along a base change of a deformation retraction.** -/
theorem descends_of_isPullback (hq : InnerFibration q) (hB : IsPullback b b' f t)
    (hK : IsPullback c c' g t) (hs : s ≫ f = g) (hsr : s ≫ r = 𝟙 K)
    (H : B ⊗ Δ[1] ⟶ B) (hH : H ≫ f = fst _ _ ≫ f) (h₀ : ι₀ ≫ H = r ≫ s) (h₁ : ι₁ ≫ H = 𝟙 B)
    (hc : r' ≫ c = b ≫ r) (hc' : r' ≫ c' = b') (w : D ⟶ S) :
    MarkedPair.Descends q (c' ≫ w) r' := by
  let s' : K' ⟶ B' := hB.lift (c ≫ s) c' (by rw [Category.assoc, hs, hK.w])
  have hs₁ : s' ≫ b = c ≫ s := hB.lift_fst _ _ _
  have hs₂ : s' ≫ b' = c' := hB.lift_snd _ _ _
  let H' : B' ⊗ Δ[1] ⟶ B' := hB.lift (b ▷ _ ≫ H) (fst _ _ ≫ b')
    (by rw [Category.assoc, hH, whiskerRight_fst_assoc, hB.w, Category.assoc])
  have hH₁ : H' ≫ b = b ▷ _ ≫ H := hB.lift_fst _ _ _
  have hH₂ : H' ≫ b' = fst _ _ ≫ b' := hB.lift_snd _ _ _
  refine MarkedPair.descends_of_section hq r' s' (hK.hom_ext ?_ ?_) (𝟙 B') (fst _ _) H' rfl ?_
    (ι₀_fst _) (ι₁_fst _) (hB.hom_ext ?_ ?_) (hB.hom_ext ?_ ?_)
  · rw [Category.assoc, hc, reassoc_of% hs₁, hsr, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hc', hs₂, Category.id_comp]
  · rw [reassoc_of% hc', reassoc_of% hH₂]
  · rw [Category.assoc, hH₁, ι₀_comp_assoc, h₀, Category.assoc, hs₁, reassoc_of% hc]
  · rw [Category.assoc, hH₂, Category.assoc, hs₂, hc', ι₀_fst_assoc]
  · rw [Category.assoc, hH₁, ι₁_comp_assoc, h₁, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hH₂, ι₁_fst_assoc, Category.id_comp]

end SatakeTheory
