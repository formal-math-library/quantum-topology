import Canon.Other.Proofs.Category.Center.Dual
import Canon.Other.Proofs.Lemmas.Category.Center.PairLinearSection

/-!
# Endofunctors commuting with pairs are objects of the centre

An endofunctor of a monoidal category that commutes coherently with tensoring by pairs of objects,
one on each side, is tensoring on the right with an object of the centre, carried past pairs by
its half-braiding, and the transformations commuting with pairs between two of these are the
morphisms of the centre.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Proposition 7.13.8.
-/

open CategoryTheory MonoidalCategory

namespace Canon.DrinfeldCenter

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object of the centre on the right of `x`, carried past the pair of `a` and `b`. -/
def throughPair (Z : DrinfeldCenter C) (a x b : C) :
    (a ⊗ (x ⊗ Z.1)) ⊗ b ⟶ ((a ⊗ x) ⊗ b) ⊗ Z.1 :=
  (α_ a x Z.1).inv ▷ b ≫ (α_ (a ⊗ x) Z.1 b).hom ≫ (a ⊗ x) ◁ (Z.2.β b).hom ≫
    (α_ (a ⊗ x) b Z.1).inv

/-- Morphisms of the centre commute with passing pairs. -/
@[reassoc]
theorem throughPair_naturality {Z W : DrinfeldCenter C} (f : Z ⟶ W) (a x b : C) :
    (a ◁ (x ◁ f.f)) ▷ b ≫ throughPair W a x b =
      throughPair Z a x b ≫ ((a ⊗ x) ⊗ b) ◁ f.f := by
  simp only [throughPair, Category.assoc]
  rw [← comp_whiskerRight_assoc, associator_inv_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, f.comm,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]

/-- Maps between right translations by objects of the centre that commute with passing pairs are
given by morphisms of the centre. -/
theorem exists_hom_of_throughPair {Z W : DrinfeldCenter C}
    (θ : tensorRight Z.1 ⟶ tensorRight W.1)
    (h : ∀ a x b, (a ◁ θ.app x) ▷ b ≫ throughPair W a x b =
      throughPair Z a x b ≫ θ.app ((a ⊗ x) ⊗ b)) :
    ∃ f : Z ⟶ W, ∀ x, θ.app x = x ◁ f.f := by
  let η : ∀ x, x ⊗ Z.1 ⟶ x ⊗ W.1 := θ.app
  have hn : ∀ {x y : C} (g : x ⟶ y), g ▷ Z.1 ≫ η y = η x ≫ g ▷ W.1 := fun g ↦ θ.naturality g
  let f : Z.1 ⟶ W.1 := (λ_ Z.1).inv ≫ η (𝟙_ C) ≫ (λ_ W.1).hom
  have h1 : η (𝟙_ C) = 𝟙_ C ◁ f := by simp [f]
  have hx : ∀ x, η x = x ◁ f := fun x ↦ by
    let e : (x ⊗ 𝟙_ C) ⊗ 𝟙_ C ≅ x := ρ_ _ ≪≫ ρ_ _
    have key : η ((x ⊗ 𝟙_ C) ⊗ 𝟙_ C) = ((x ⊗ 𝟙_ C) ⊗ 𝟙_ C) ◁ f := by
      have hq : ∀ V : DrinfeldCenter C, IsIso (throughPair V x (𝟙_ C) (𝟙_ C)) := fun V ↦ by
        unfold throughPair; infer_instance
      have h' : (x ◁ η (𝟙_ C)) ▷ 𝟙_ C ≫ throughPair W x (𝟙_ C) (𝟙_ C) =
          throughPair Z x (𝟙_ C) (𝟙_ C) ≫ η ((x ⊗ 𝟙_ C) ⊗ 𝟙_ C) := h x (𝟙_ C) (𝟙_ C)
      have hb : ∀ V : DrinfeldCenter C,
          (V.2.β (𝟙_ C)).hom = (ρ_ V.1).hom ≫ (λ_ V.1).inv := fun V ↦ halfBraiding_unit V.2
      have := hq Z
      rw [← cancel_epi (throughPair Z x (𝟙_ C) (𝟙_ C)), ← h', h1]
      simp only [throughPair, hb]
      monoidal
    rw [← cancel_epi (e.hom ▷ Z.1), hn, key, whisker_exchange]
  refine ⟨⟨f, fun b ↦ ?_⟩, hx⟩
  have h' : (𝟙_ C ◁ η (𝟙_ C)) ▷ b ≫ throughPair W (𝟙_ C) (𝟙_ C) b =
      throughPair Z (𝟙_ C) (𝟙_ C) b ≫ η ((𝟙_ C ⊗ 𝟙_ C) ⊗ b) := h (𝟙_ C) (𝟙_ C) b
  rw [h1, hx] at h'
  have conj : ∀ {V : C} (β : V ⊗ b ⟶ b ⊗ V),
      ((𝟙_ C ◁ (λ_ V).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) V).inv) ▷ b ≫ (α_ _ V b).hom ≫
        (𝟙_ C ⊗ 𝟙_ C) ◁ β ≫ (α_ _ b V).inv ≫
          (((λ_ (𝟙_ C)).hom ▷ b) ≫ (λ_ b).hom) ▷ V = (λ_ V).hom ▷ b ≫ β := fun β ↦ by monoidal
  rw [← cancel_epi ((λ_ Z.1).hom ▷ b)]
  calc (λ_ Z.1).hom ▷ b ≫ f ▷ b ≫ (W.2.β b).hom
      = (𝟙_ C ◁ f) ▷ b ≫ (λ_ W.1).hom ▷ b ≫ (W.2.β b).hom := by
        rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, leftUnitor_naturality]
    _ = (𝟙_ C ◁ (λ_ Z.1).inv) ▷ b ≫ ((𝟙_ C ◁ (𝟙_ C ◁ f)) ▷ b ≫
        throughPair W (𝟙_ C) (𝟙_ C) b) ≫
          (((λ_ (𝟙_ C)).hom ▷ b) ≫ (λ_ b).hom) ▷ W.1 := by
        rw [← conj]
        simp only [throughPair, Category.assoc]
        monoidal
    _ = ((λ_ Z.1).hom ▷ b ≫ (Z.2.β b).hom) ≫ b ◁ f := by
        rw [h', ← conj]
        simp only [throughPair, Category.assoc]
        rw [whisker_exchange]
        simp
    _ = _ := Category.assoc _ _ _

/-- An endofunctor that commutes coherently with tensoring by pairs is tensoring on the right with
an object of the centre, carried past pairs by its half-braiding. -/
theorem exists_center_of_pairLinear (G : C ⥤ C)
    (Θ : ∀ a b x : C, (a ⊗ G.obj x) ⊗ b ≅ G.obj ((a ⊗ x) ⊗ b))
    (hΘ₁ : ∀ {a a' : C} (f : a ⟶ a') (b x : C),
      (f ▷ G.obj x) ▷ b ≫ (Θ a' b x).hom = (Θ a b x).hom ≫ G.map ((f ▷ x) ▷ b))
    (hΘ₂ : ∀ (a : C) {b b' : C} (g : b ⟶ b') (x : C),
      (a ⊗ G.obj x) ◁ g ≫ (Θ a b' x).hom = (Θ a b x).hom ≫ G.map ((a ⊗ x) ◁ g))
    (hΘ₃ : ∀ (a b : C) {x x' : C} (h : x ⟶ x'),
      (a ◁ G.map h) ▷ b ≫ (Θ a b x').hom = (Θ a b x).hom ≫ G.map ((a ◁ h) ▷ b))
    (hΘ₄ : ∀ a a' b b' x : C,
      (Θ (a ⊗ a') (b' ⊗ b) x).hom ≫ G.map (pairAssoc a a' b b' x).hom =
        (pairAssoc a a' b b' (G.obj x)).hom ≫ (a ◁ (Θ a' b' x).hom) ▷ b ≫
          (Θ a b ((a' ⊗ x) ⊗ b')).hom)
    (hΘ₅ : ∀ x : C, (Θ (𝟙_ C) (𝟙_ C) x).hom ≫ G.map ((ρ_ (𝟙_ C ⊗ x)).hom ≫ (λ_ x).hom) =
      (ρ_ (𝟙_ C ⊗ G.obj x)).hom ≫ (λ_ (G.obj x)).hom) :
    ∃ (Z : DrinfeldCenter C) (σ : tensorRight Z.1 ≅ G), Nonempty (Z.1 ≅ G.obj (𝟙_ C)) ∧
      ∀ a x b, (a ◁ σ.hom.app x) ▷ b ≫ (Θ a b x).hom =
        throughPair Z a x b ≫ σ.hom.app ((a ⊗ x) ⊗ b) := by
  let _ := MonoidalCategory.selfLeftAction C
  let _ := MonoidalCategory.selRightfAction C
  obtain ⟨_, _, -, -, hmid, hK⟩ := exists_bilinearStructure G Θ hΘ₁ hΘ₂ hΘ₃ hΘ₄ hΘ₅
  let Z := ofBilinearEndofunctor G hmid
  let l := fun a x ↦ leftComparison G a x
  let t := fun x b ↦ rightComparison G x b
  have hl : ∀ a x, IsIso (l a x) := fun a x ↦ (Functor.LeftLinear.μₗIso G a x).isIso_hom
  have hnl : ∀ {x y : C} (g : x ⟶ y),
      g ▷ G.obj (𝟙_ C) ≫ l y (𝟙_ C) = l x (𝟙_ C) ≫ G.map (g ▷ 𝟙_ C) :=
    fun g ↦ Functor.LaxLeftLinear.μₗ_naturality_left G g (𝟙_ C)
  let σ₀ : ∀ x, x ⊗ G.obj (𝟙_ C) ≅ G.obj x := fun x ↦ asIso (l x (𝟙_ C)) ≪≫ G.mapIso (ρ_ x)
  let σ : tensorRight Z.1 ≅ G := NatIso.ofComponents σ₀ fun {x y} g ↦ by
    change g ▷ G.obj (𝟙_ C) ≫ l y (𝟙_ C) ≫ G.map (ρ_ y).hom =
      (l x (𝟙_ C) ≫ G.map (ρ_ x).hom) ≫ G.map g
    rw [reassoc_of% hnl, ← G.map_comp, rightUnitor_naturality, Category.assoc, ← G.map_comp]
  refine ⟨Z, σ, ⟨Iso.refl _⟩, fun a x b ↦ ?_⟩
  let q : G.obj (𝟙_ C) ⊗ b ⟶ b ⊗ G.obj (𝟙_ C) := (Z.2.β b).hom
  have hq : q ≫ l b (𝟙_ C) = t (𝟙_ C) b ≫ G.map ((λ_ b).hom ≫ (ρ_ b).inv) :=
    ofBilinearEndofunctor_β G hmid b
  change (a ◁ (l x (𝟙_ C) ≫ G.map (ρ_ x).hom)) ▷ b ≫ (Θ a b x).hom =
    ((α_ a x (G.obj (𝟙_ C))).inv ▷ b ≫ (α_ (a ⊗ x) (G.obj (𝟙_ C)) b).hom ≫ (a ⊗ x) ◁ q ≫
      (α_ (a ⊗ x) b (G.obj (𝟙_ C))).inv) ≫ l ((a ⊗ x) ⊗ b) (𝟙_ C) ≫ G.map (ρ_ _).hom
  have h1 : a ◁ (l x (𝟙_ C) ≫ G.map (ρ_ x).hom) ≫ l a x =
      (α_ a x (G.obj (𝟙_ C))).inv ≫ l (a ⊗ x) (𝟙_ C) ≫ G.map (ρ_ (a ⊗ x)).hom := by
    rw [reassoc_of% leftComparison_assoc G a x (𝟙_ C), MonoidalCategory.whiskerLeft_comp,
      Category.assoc, leftComparison_naturality]
    simp only [← G.map_comp]
    rw [show (α_ a x (𝟙_ C)).inv ≫ (ρ_ (a ⊗ x)).hom = a ◁ (ρ_ x).hom by monoidal]
  have h2 : ∀ y, (l y (𝟙_ C) ≫ G.map (ρ_ y).hom) ▷ b ≫ t y b =
      (α_ y (G.obj (𝟙_ C)) b).hom ≫ y ◁ q ≫ (α_ y b (G.obj (𝟙_ C))).inv ≫
        l (y ⊗ b) (𝟙_ C) ≫ G.map (ρ_ (y ⊗ b)).hom := fun y ↦ by
    rw [comp_whiskerRight, Category.assoc, rightComparison_naturality]
    have hm : l y (𝟙_ C) ▷ b ≫ t (y ⊗ 𝟙_ C) b =
        (α_ y (G.obj (𝟙_ C)) b).hom ≫ y ◁ t (𝟙_ C) b ≫ l y (𝟙_ C ⊗ b) ≫
          G.map (α_ y (𝟙_ C) b).inv := by
      rw [← reassoc_of% hmid y (𝟙_ C) b, ← G.map_comp, Iso.hom_inv_id, G.map_id,
        Category.comp_id]
    rw [reassoc_of% hm, reassoc_of% leftComparison_assoc G y b (𝟙_ C),
      ← MonoidalCategory.whiskerLeft_comp_assoc, hq, MonoidalCategory.whiskerLeft_comp_assoc,
      reassoc_of% leftComparison_naturality G y]
    simp only [← G.map_comp]
    rw [show y ◁ ((λ_ b).hom ≫ (ρ_ b).inv) ≫ (α_ y b (𝟙_ C)).inv ≫ (ρ_ (y ⊗ b)).hom =
      (α_ y (𝟙_ C) b).inv ≫ (ρ_ y).hom ▷ b by monoidal]
  rw [hK, ← comp_whiskerRight_assoc, h1, comp_whiskerRight_assoc, h2]
  simp only [Category.assoc]

end Canon.DrinfeldCenter
