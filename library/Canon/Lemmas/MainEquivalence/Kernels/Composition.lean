import Canon.Lemmas.CategoryTheory.NaturalUniversalArrows
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Composition of functors with kernels

A correspondence of monoidal categories consists of functors `a : X ⥤ H` and `b : Y ⥤ H`.  An object
`K` of `H`, the kernel, gives a functor from `X` to `Y`: to `x` belongs the object `y` with a
universal arrow from `a x ⊗ K` to `b y`.  With pullbacks of sheaves as functors this is pullback,
tensor product with `K` and pushforward.  The composite of two such functors has a kernel, too: the
pushforward of the exterior product of the two kernels.

Let `P` be over the two correspondences `H₁` and `H₂` and over the composite one `H₃`, and let `κ`
be an arrow from the exterior product of `K₁` and `K₂` on `P` to a kernel `K₃` on `H₃`.  If the
universal arrows for `K₁` stay universal on `P` after multiplication with `K₂`, and `κ` stays
universal after multiplication with objects from `H₃`, then `K₃` is a kernel of the composite.

## Main results

* `CategoryTheory.KernelFunctor.exists_comp`: the kernel of a composite.
* `CategoryTheory.KernelFunctor.exists_transpose`: the case of a pairing, which moves a kernel from
  one side to the other.
-/

noncomputable section

namespace CategoryTheory.KernelFunctor

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.IsUniversalArrowTo

variable {D X Y Z H₁ H₂ H₃ P : Type*} [Category* D] [Category* X] [Category* Y] [Category* Z]
  [Category* H₁] [Category* H₂] [Category* H₃] [Category* P] [MonoidalCategory H₁]
  [MonoidalCategory H₂] [MonoidalCategory H₃] [MonoidalCategory P] {F : D ⥤ X} {Φ : D ⥤ Y}
  {Ψ : D ⥤ Z} {a₁ : X ⥤ H₁} {b₁ : Y ⥤ H₁} {a₂ : Y ⥤ H₂} {b₂ : Z ⥤ H₂} {a₃ : X ⥤ H₃} {b₃ : Z ⥤ H₃}
  {p₁ : H₁ ⥤ P} {p₂ : H₂ ⥤ P} {m : H₃ ⥤ P} [p₁.Monoidal] [p₂.Monoidal] [m.Monoidal]
  {K₁ : H₁} {K₂ : H₂} {K₃ : H₃}

/-- The arrow from the exterior product of two kernels to their composite, multiplied with the
images of objects. -/
def kernelArrow (i : a₁ ⋙ p₁ ≅ a₃ ⋙ m) (κ : p₁.obj K₁ ⊗ p₂.obj K₂ ⟶ m.obj K₃) :
    (a₁ ⋙ tensorRight K₁) ⋙ p₁ ⋙ tensorRight (p₂.obj K₂) ⟶ (a₃ ⋙ tensorRight K₃) ⋙ m where
  app x := δ p₁ (a₁.obj x) K₁ ▷ p₂.obj K₂ ≫ (α_ _ _ _).hom ≫ (i.hom.app x ⊗ₘ κ) ≫
    μ m (a₃.obj x) K₃
  naturality x y f := by
    have h := i.hom.naturality f
    dsimp at h ⊢
    rw [← comp_whiskerRight_assoc, ← δ_natural_left, comp_whiskerRight_assoc,
      associator_naturality_left_assoc, Category.assoc, Category.assoc, Category.assoc,
      ← μ_natural_left, whiskerRight_comp_tensorHom_assoc, tensorHom_comp_whiskerRight_assoc, h]

/-- The composite of the arrows of two functors with kernels. -/
def compositeArrow (η : F ⋙ a₁ ⋙ tensorRight K₁ ⟶ Φ ⋙ b₁)
    (ζ : Φ ⋙ a₂ ⋙ tensorRight K₂ ⟶ Ψ ⋙ b₂) (j : b₁ ⋙ p₁ ≅ a₂ ⋙ p₂) (l : b₂ ⋙ p₂ ≅ b₃ ⋙ m) :
    F ⋙ (a₁ ⋙ tensorRight K₁) ⋙ p₁ ⋙ tensorRight (p₂.obj K₂) ⟶ Ψ ⋙ b₃ ⋙ m where
  app d := (p₁.map (η.app d) ≫ j.hom.app (Φ.obj d)) ▷ p₂.obj K₂ ≫ μ p₂ (a₂.obj (Φ.obj d)) K₂ ≫
    p₂.map (ζ.app d) ≫ l.hom.app (Ψ.obj d)
  naturality c d f := by
    have h₁ := η.naturality f
    have h₂ := ζ.naturality f
    have h := j.hom.naturality (Φ.map f)
    have h' := l.hom.naturality (Ψ.map f)
    dsimp at h₁ h₂ h h' ⊢
    rw [← comp_whiskerRight_assoc, ← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h]
    simp only [comp_whiskerRight, Category.assoc]
    rw [μ_natural_left_assoc, ← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc, h']

/-- **The composite of functors with kernels has a kernel**, the pushforward of the exterior
product. -/
theorem exists_comp {η : F ⋙ a₁ ⋙ tensorRight K₁ ⟶ Φ ⋙ b₁} {ζ : Φ ⋙ a₂ ⋙ tensorRight K₂ ⟶ Ψ ⋙ b₂}
    (i : a₁ ⋙ p₁ ≅ a₃ ⋙ m) (j : b₁ ⋙ p₁ ≅ a₂ ⋙ p₂) (l : b₂ ⋙ p₂ ≅ b₃ ⋙ m)
    {κ : p₁.obj K₁ ⊗ p₂.obj K₂ ⟶ m.obj K₃}
    (hη : ∀ d, p₂.IsUniversalArrowTo ((p₁.map (η.app d) ≫ j.hom.app (Φ.obj d)) ▷ p₂.obj K₂ ≫
      μ p₂ (a₂.obj (Φ.obj d)) K₂))
    (hζ : ∀ d, b₂.IsUniversalArrowTo (ζ.app d))
    (hκ : ∀ h, m.IsUniversalArrowTo (m.obj h ◁ κ ≫ μ m h K₃)) :
    ∃ θ : F ⋙ a₃ ⋙ tensorRight K₃ ⟶ Ψ ⋙ b₃,
      Functor.whiskerLeft F (kernelArrow i κ) ≫ Functor.whiskerRight θ m =
        compositeArrow η ζ j l ∧ ∀ d, b₃.IsUniversalArrowTo (θ.app d) := by
  have h₁ (d : D) : m.IsUniversalArrowTo ((kernelArrow i κ).app (F.obj d)) := by
    have e : (kernelArrow i κ).app (F.obj d) =
        (δ p₁ (a₁.obj (F.obj d)) K₁ ▷ p₂.obj K₂ ≫ (α_ _ _ _).hom ≫ i.hom.app (F.obj d) ▷ _) ≫
          m.obj (a₃.obj (F.obj d)) ◁ κ ≫ μ m _ K₃ := by
      simp [kernelArrow, tensorHom_def]
    rw [e]
    exact (precomp_iff _ _).2 (hκ _)
  have h₂ (d : D) : (b₃ ⋙ m).IsUniversalArrowTo ((compositeArrow η ζ j l).app d) := by
    have h := (comp_iso_iff l _).2 ((comp_iff (G := b₂) (hη d) (ζ.app d)).2 (hζ d))
    simpa [compositeArrow] using h
  obtain ⟨θ, hθ⟩ := (whiskeringRight (G := m) (J := F ⋙ a₃ ⋙ tensorRight K₃)
    (η := Functor.whiskerLeft F (kernelArrow i κ)) h₁ (Ψ ⋙ b₃)).2 (compositeArrow η ζ j l)
  refine ⟨θ, hθ, fun d => ?_⟩
  have h := h₂ d
  rw [← hθ] at h
  exact (comp_iff (G := b₃) (h₁ d) (θ.app d)).1 h

/-- **A kernel moves from one side of a pairing to the other**: if `Φ` has the kernel `S` and `κ` is
universal from `S ⊗ c A` to `c' N`, then pairing `Φ` with `A` is pairing with `N`. -/
theorem exists_transpose {Y' W : Type*} [Category* Y'] [Category* W] [MonoidalCategory Y]
    [MonoidalCategory Y'] [MonoidalCategory W] {c : Y ⥤ W} {c' : Y' ⥤ W} [c.Monoidal] [c'.Monoidal]
    {p : Z ⥤ Y} {p' : Z ⥤ Y'} (l : p ⋙ c ≅ p' ⋙ c') {G : D ⥤ Y'} {S : W} {A : Y} {N : Y'}
    {η : G ⋙ c' ⋙ tensorRight S ⟶ Φ ⋙ c} {ζ : Φ ⋙ tensorRight A ⟶ Ψ ⋙ p}
    {κ : S ⊗ c.obj A ⟶ c'.obj N}
    (hη : ∀ d, c.IsUniversalArrowTo (η.app d ▷ c.obj A ≫ μ c (Φ.obj d) A))
    (hζ : ∀ d, p.IsUniversalArrowTo (ζ.app d))
    (hκ : ∀ y, c'.IsUniversalArrowTo (c'.obj y ◁ κ ≫ μ c' y N)) :
    ∃ θ : G ⋙ tensorRight N ⟶ Ψ ⋙ p', ∀ d, p'.IsUniversalArrowTo (θ.app d) := by
  obtain ⟨θ, -, h⟩ := exists_comp (a₁ := c') (b₁ := c) (a₂ := 𝟭 Y) (b₂ := p) (a₃ := 𝟭 Y')
    (b₃ := p') (p₁ := 𝟭 W) (p₂ := c) (m := c') (K₁ := S) (K₂ := A) (K₃ := N) (η := η) (ζ := ζ)
    (κ := κ) (Iso.refl _) (Iso.refl _) l (fun d => by simpa using hη d) hζ hκ
  exact ⟨θ, h⟩

end CategoryTheory.KernelFunctor

end
