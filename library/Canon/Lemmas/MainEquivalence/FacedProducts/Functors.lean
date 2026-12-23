import Canon.Lemmas.MainEquivalence.FacedProducts.Basic

/-!
# Products of values after a monoidal functor

Products of the values of a functor give products of its values on the objects of a monoidal
functor.

## Main definition and result

* `MainEquivalence.FacedSpaces.Product.precomp`
* `MainEquivalence.FacedSpaces.Product.IsUniversal.precomp`: universal products stay universal.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory MonoidalCategory SatakeTheory Functor.LaxMonoidal

noncomputable section

namespace MainEquivalence.FacedSpaces.Product

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {𝒞 : ℬ → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] {S : FacedSpaces ℬ} {κ : PullbackComp pull}
  {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C] {U : C ⥤ 𝒞 S.pairs}
  {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D] (μ' : S.Product κ U) (G : D ⥤ C)
  [G.Monoidal]

/-- The products of the values at the objects of a monoidal functor. -/
def precomp : S.Product κ (G ⋙ U) where
  mul V W := μ'.mul (G.obj V) (G.obj W) ≫ (pull _).map (U.map (μ G V W))
  naturality {V V' W W'} f g := by
    have h := μ'.naturality (G.map f) (G.map g)
    simp only [Functor.comp_map]
    rw [reassoc_of% h, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, μ_natural]
  assoc V W Z := by
    have h₁ := mulOn_comp_left (κ := κ) μ'.naturality (μ G V W)
      (μ G (V ⊗ W) Z ≫ G.map (α_ V W Z).hom)
    have h₂ := mulOn_comp_right (κ := κ) μ'.naturality (μ G W Z) (μ G V (W ⊗ Z))
    have h₃ := congrArg (· ≫ (pull _).map (U.map (G.obj V ◁ μ G W Z ≫ μ G V (W ⊗ Z))))
      (μ'.assoc (G.obj V) (G.obj W) (G.obj Z))
    rw [associativity] at h₁
    simp only [Category.assoc, ← Functor.map_comp] at h₃
    refine Eq.trans ?_ (h₁.trans (h₃.trans (congrArg (_ ≫ ·) h₂.symm)))
    refine congrArg (_ ≫ ·) ((mulOn_comp_map κ 0 2 3 _ _).symm.trans (congrArg _ ?_))
    simp only [Functor.map_comp, Functor.comp_map, Category.assoc]

variable {μ'} in
/-- Universal products stay universal. -/
theorem IsUniversal.precomp (h : μ'.IsUniversal) : (μ'.precomp G).IsUniversal := fun V W =>
  (Functor.IsUniversalArrowTo.postcomp_iff (U.map (μ G V W)) _).2 (h _ _)

end MainEquivalence.FacedSpaces.Product

end
