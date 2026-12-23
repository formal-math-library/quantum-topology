import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.Balance

/-!
# Absorbing outer central functors into pairs

For a monoidal functor on pairs, identifications of the values of a monoidal functor with images
of pairs having a unit in one place absorb tensor products into the other factor, coherently and
compatibly with the balancing.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  {E : Type u₄} [Category.{v₄} E] [MonoidalCategory E]
  {B : Type u₅} [Category.{v₅} B] [MonoidalCategory B]
  (P : C × D ⥤ T) [P.Monoidal] {H : E ⥤ T}

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory T] [P.Monoidal] in
/-- Regrouping a conjugate by images with inverse outer factors. -/
theorem map_regroup {x x' a b y : C × D} {m : P.obj a ⟶ P.obj b} {f : x ⟶ a} {f₁ : x ⟶ x'}
    {f₂ : x' ⟶ a} {g : b ⟶ y} {g' : y ⟶ b} (hf : f = f₁ ≫ f₂) (hg : g ≫ g' = 𝟙 b) :
    P.map f ≫ (m ≫ P.map g) ≫ P.map g' = P.map f₁ ≫ P.map f₂ ≫ m := by
  subst hf
  rw [Category.assoc, ← P.map_comp, hg, P.map_id, Category.comp_id, P.map_comp, Category.assoc]

section Right

variable {G : E ⥤ D} (r : ∀ e, H.obj e ≅ P.obj (𝟙_ C, G.obj e))

/-- A tensor product with a value of the functor, absorbed into the second factor. -/
def absorbRight (c : C) (d : D) (e : E) : P.obj (c, d) ⊗ H.obj e ≅ P.obj (c, d ⊗ G.obj e) :=
  whiskerLeftIso _ (r e) ≪≫ Functor.Monoidal.μIso P (c, d) (𝟙_ C, G.obj e) ≪≫
    P.mapIso ((ρ_ c).prod (Iso.refl (d ⊗ G.obj e)))

omit [MonoidalCategory E] in
/-- The absorption into the second factor, unfolded. -/
theorem absorbRight_hom (c : C) (d : D) (e : E) :
    (absorbRight P r c d e).hom = P.obj (c, d) ◁ (r e).hom ≫ μ P (c, d) (𝟙_ C, G.obj e) ≫
      P.map ((ρ_ c).hom ×ₘ 𝟙 (d ⊗ G.obj e)) :=
  rfl

omit [MonoidalCategory E] in
/-- The absorption into the second factor is natural in the pair. -/
theorem absorbRight_naturality {c c' : C} (f : c ⟶ c') {d d' : D} (g : d ⟶ d') (e : E) :
    P.map (f ×ₘ g) ▷ H.obj e ≫ (absorbRight P r c' d' e).hom =
      (absorbRight P r c d e).hom ≫ P.map (f ×ₘ g ▷ G.obj e) := by
  simp only [absorbRight_hom, Category.assoc]
  rw [← whisker_exchange_assoc, μ_natural_left_assoc, ← P.map_comp, ← P.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · change f ▷ 𝟙_ C ≫ (ρ_ c').hom = (ρ_ c).hom ≫ f
    simp
  · change g ▷ _ ≫ 𝟙 _ = 𝟙 _ ≫ g ▷ _
    simp

omit [MonoidalCategory E] in
/-- The absorption into the second factor is natural in the object absorbed. -/
theorem absorbRight_naturality_right
    (hr : ∀ {e e' : E} (f : e ⟶ e'), H.map f ≫ (r e').hom =
      (r e).hom ≫ P.map (𝟙 (𝟙_ C) ×ₘ G.map f))
    (c : C) (d : D) {e e' : E} (f : e ⟶ e') :
    P.obj (c, d) ◁ H.map f ≫ (absorbRight P r c d e').hom =
      (absorbRight P r c d e).hom ≫ P.map (𝟙 c ×ₘ d ◁ G.map f) := by
  simp only [absorbRight_hom, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hr, MonoidalCategory.whiskerLeft_comp_assoc,
    μ_natural_right_assoc, ← P.map_comp, ← P.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · change c ◁ 𝟙 _ ≫ (ρ_ c).hom = (ρ_ c).hom ≫ 𝟙 c
    simp
  · change d ◁ _ ≫ 𝟙 _ = 𝟙 _ ≫ d ◁ _
    simp

omit [MonoidalCategory B] [MonoidalCategory E] in
/-- The absorption into the second factor commutes with the balancing. -/
theorem absorbRight_middleBalance {F : B ⥤ DrinfeldCenter C} {K : B ⥤ DrinfeldCenter D}
    {θ : (F ⋙ DrinfeldCenter.forget C) ⋙ inclLeft C D ⋙ P ≅
      (K ⋙ DrinfeldCenter.forget D) ⋙ inclRight C D ⋙ P}
    (hθ : MiddleCrosses θ) (c : C) (b : B) (d : D) (e : E) :
    (middleBalance θ c b d).hom ▷ H.obj e ≫ (absorbRight P r c ((K.obj b).1 ⊗ d) e).hom =
      (absorbRight P r (c ⊗ (F.obj b).1) d e).hom ≫ (middleBalance θ c b (d ⊗ G.obj e)).hom ≫
        P.map (𝟙 c ×ₘ (α_ (K.obj b).1 d (G.obj e)).inv) := by
  let m : P.obj (c ⊗ (F.obj b).1, d) ⟶ P.obj (c, (K.obj b).1 ⊗ d) := (middleBalance θ c b d).hom
  have h : δ P (c ⊗ (F.obj b).1, d) (𝟙_ C, G.obj e) ≫ m ▷ P.obj (𝟙_ C, G.obj e) ≫
      μ P (c, (K.obj b).1 ⊗ d) (𝟙_ C, G.obj e) = _ :=
    middleBalance_whiskerRight hθ c b d (G.obj e)
  have h' : m ▷ P.obj (𝟙_ C, G.obj e) ≫ μ P (c, (K.obj b).1 ⊗ d) (𝟙_ C, G.obj e) =
      μ P (c ⊗ (F.obj b).1, d) (𝟙_ C, G.obj e) ≫
        P.map ((ρ_ (c ⊗ (F.obj b).1)).hom ×ₘ 𝟙 (d ⊗ G.obj e)) ≫
          (middleBalance θ c b (d ⊗ G.obj e)).hom ≫
            P.map ((ρ_ c).inv ×ₘ (α_ (K.obj b).1 d (G.obj e)).inv) := by
    rw [← h, Functor.Monoidal.μ_δ_assoc]
  change m ▷ H.obj e ≫ _ = _
  simp only [absorbRight_hom, Category.assoc]
  rw [← whisker_exchange_assoc, reassoc_of% h']
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (P.map_comp _ _).symm.trans (congrArg P.map (Prod.ext ?_ ?_))
  · exact (ρ_ c).inv_hom_id
  · exact Category.comp_id _

variable [H.Monoidal] [G.Monoidal]

/-- The absorption into the second factor respects tensor products. -/
theorem absorbRight_assoc
    (hr : ∀ e e', μ H e e' ≫ (r (e ⊗ e')).hom = ((r e).hom ⊗ₘ (r e').hom) ≫
      μ P (𝟙_ C, G.obj e) (𝟙_ C, G.obj e') ≫ P.map ((λ_ (𝟙_ C)).hom ×ₘ μ G e e'))
    (c : C) (d : D) (e e' : E) :
    (absorbRight P r c d (e ⊗ e')).hom ≫
        P.map (𝟙 c ×ₘ (d ◁ δ G e e' ≫ (α_ d (G.obj e) (G.obj e')).inv)) =
      (P.obj (c, d) ◁ δ H e e' ≫ (α_ _ _ _).inv) ≫
        (absorbRight P r c d e).hom ▷ H.obj e' ≫ (absorbRight P r c (d ⊗ G.obj e) e').hom := by
  let y : C × D := (𝟙_ C, G.obj e)
  let y' : C × D := (𝟙_ C, G.obj e')
  let z : C × D := (c, d)
  let f : z ⊗ y ⟶ (c, d ⊗ G.obj e) := (ρ_ c).hom ×ₘ 𝟙 _
  have hr' : (r (e ⊗ e')).hom = δ H e e' ≫ ((r e).hom ⊗ₘ (r e').hom) ≫
      μ P y y' ≫ P.map ((λ_ (𝟙_ C)).hom ×ₘ μ G e e') := by
    rw [← hr e e', Functor.Monoidal.δ_μ_assoc]
  simp only [absorbRight_hom, hr', MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, ← P.map_comp]
  refine congrArg (_ ≫ ·) ?_
  rw [← whisker_exchange_assoc]
  change P.obj z ◁ _ ≫ P.obj z ◁ μ P y y' ≫ P.obj z ◁ P.map _ ≫ μ P z _ ≫ _ =
    _ ≫ _ ≫ μ P z y ▷ H.obj e' ≫ _ ≫ _ ≫ μ P _ y' ≫ _
  rw [μ_natural_right_assoc, ← P.map_comp]
  have hassoc : P.obj z ◁ μ P y y' ≫ μ P z (y ⊗ y') = (α_ _ _ _).inv ≫
      μ P z y ▷ P.obj y' ≫ μ P (z ⊗ y) y' ≫ P.map (α_ z y y').hom := by
    rw [Functor.LaxMonoidal.associativity, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hassoc, ← whisker_exchange_assoc, μ_natural_left_assoc]
  simp only [← P.map_comp]
  rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, ← associator_inv_naturality_middle_assoc]
  congr 5
  refine congrArg P.map (Prod.ext ?_ ?_)
  · change (α_ c _ _).hom ≫ c ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ c).hom ≫ 𝟙 c =
      (ρ_ c).hom ▷ _ ≫ (ρ_ c).hom
    monoidal
  · change (α_ d _ _).hom ≫ d ◁ μ G e e' ≫ 𝟙 _ ≫ d ◁ δ G e e' ≫ (α_ d _ _).inv = 𝟙 _ ▷ _ ≫ 𝟙 _
    rw [Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ]
    simp

/-- The absorption into the second factor respects units. -/
theorem absorbRight_unit
    (hr : ε H ≫ (r (𝟙_ E)).hom = ε P ≫ P.map (𝟙 (𝟙_ C) ×ₘ ε G)) (c : C) (d : D) :
    (absorbRight P r c d (𝟙_ E)).hom ≫ P.map (𝟙 c ×ₘ (d ◁ η G ≫ (ρ_ d).hom)) =
      P.obj (c, d) ◁ η H ≫ (ρ_ (P.obj (c, d))).hom := by
  have hr' : (r (𝟙_ E)).hom = η H ≫ ε P ≫ P.map (𝟙 (𝟙_ C) ×ₘ ε G) := by
    rw [← hr, Functor.Monoidal.η_ε_assoc]
  simp only [absorbRight_hom, hr', MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← P.map_comp]
  rw [μ_natural_right_assoc, ← P.map_comp, Functor.LaxMonoidal.right_unitality P (c, d)]
  congr 4
  refine Prod.ext ?_ ?_
  · change c ◁ 𝟙 _ ≫ (ρ_ c).hom ≫ 𝟙 c = (ρ_ c).hom
    simp
  · change d ◁ ε G ≫ 𝟙 _ ≫ d ◁ η G ≫ (ρ_ d).hom = (ρ_ d).hom
    rw [Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.ε_η]
    simp

end Right

section Left

variable {F : E ⥤ C} (l : ∀ a, H.obj a ≅ P.obj (F.obj a, 𝟙_ D))

/-- A tensor product with a value of the functor, absorbed into the first factor. -/
def absorbLeft (a : E) (c : C) (d : D) : H.obj a ⊗ P.obj (c, d) ≅ P.obj (F.obj a ⊗ c, d) :=
  whiskerRightIso (l a) _ ≪≫ Functor.Monoidal.μIso P (F.obj a, 𝟙_ D) (c, d) ≪≫
    P.mapIso ((Iso.refl (F.obj a ⊗ c)).prod (λ_ d))

omit [MonoidalCategory E] in
/-- The absorption into the first factor, unfolded. -/
theorem absorbLeft_hom (a : E) (c : C) (d : D) :
    (absorbLeft P l a c d).hom = (l a).hom ▷ P.obj (c, d) ≫ μ P (F.obj a, 𝟙_ D) (c, d) ≫
      P.map (𝟙 (F.obj a ⊗ c) ×ₘ (λ_ d).hom) :=
  rfl

omit [MonoidalCategory E] in
/-- The absorption into the first factor is natural in the pair. -/
theorem absorbLeft_naturality (a : E) {c c' : C} (f : c ⟶ c') {d d' : D} (g : d ⟶ d') :
    H.obj a ◁ P.map (f ×ₘ g) ≫ (absorbLeft P l a c' d').hom =
      (absorbLeft P l a c d).hom ≫ P.map (F.obj a ◁ f ×ₘ g) := by
  simp only [absorbLeft_hom, Category.assoc]
  rw [whisker_exchange_assoc, μ_natural_right_assoc, ← P.map_comp, ← P.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · change _ ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ _ ◁ f
    simp
  · change 𝟙_ D ◁ g ≫ (λ_ d').hom = (λ_ d).hom ≫ g
    simp

omit [MonoidalCategory E] in
/-- The absorption into the first factor is natural in the object absorbed. -/
theorem absorbLeft_naturality_left
    (hl : ∀ {a a' : E} (f : a ⟶ a'), H.map f ≫ (l a').hom =
      (l a).hom ≫ P.map (F.map f ×ₘ 𝟙 (𝟙_ D)))
    {a a' : E} (f : a ⟶ a') (c : C) (d : D) :
    H.map f ▷ P.obj (c, d) ≫ (absorbLeft P l a' c d).hom =
      (absorbLeft P l a c d).hom ≫ P.map (F.map f ▷ c ×ₘ 𝟙 d) := by
  simp only [absorbLeft_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, hl, comp_whiskerRight_assoc, μ_natural_left_assoc,
    ← P.map_comp, ← P.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · change _ ▷ c ≫ 𝟙 _ = 𝟙 _ ≫ _ ▷ c
    simp
  · change 𝟙 _ ▷ d ≫ (λ_ d).hom = (λ_ d).hom ≫ 𝟙 d
    simp

omit [MonoidalCategory B] [MonoidalCategory E] in
/-- The absorption into the first factor commutes with the balancing. -/
theorem absorbLeft_middleBalance {K : B ⥤ DrinfeldCenter C} {K' : B ⥤ DrinfeldCenter D}
    {θ : (K ⋙ DrinfeldCenter.forget C) ⋙ inclLeft C D ⋙ P ≅
      (K' ⋙ DrinfeldCenter.forget D) ⋙ inclRight C D ⋙ P}
    (hθ : MiddleCrosses θ) (a : E) (c : C) (b : B) (d : D) :
    H.obj a ◁ (middleBalance θ c b d).hom ≫ (absorbLeft P l a c ((K'.obj b).1 ⊗ d)).hom =
      (absorbLeft P l a (c ⊗ (K.obj b).1) d).hom ≫
        P.map ((α_ (F.obj a) c (K.obj b).1).inv ×ₘ 𝟙 d) ≫
          (middleBalance θ (F.obj a ⊗ c) b d).hom := by
  let m : P.obj (c ⊗ (K.obj b).1, d) ⟶ P.obj (c, (K'.obj b).1 ⊗ d) := (middleBalance θ c b d).hom
  have h : δ P (F.obj a, 𝟙_ D) (c ⊗ (K.obj b).1, d) ≫ P.obj (F.obj a, 𝟙_ D) ◁ m ≫
      μ P (F.obj a, 𝟙_ D) (c, (K'.obj b).1 ⊗ d) = _ :=
    whiskerLeft_middleBalance hθ (F.obj a) c b d
  have h' : P.obj (F.obj a, 𝟙_ D) ◁ m ≫ μ P (F.obj a, 𝟙_ D) (c, (K'.obj b).1 ⊗ d) =
      μ P (F.obj a, 𝟙_ D) (c ⊗ (K.obj b).1, d) ≫
        P.map ((α_ (F.obj a) c (K.obj b).1).inv ×ₘ (λ_ d).hom) ≫
          (middleBalance θ (F.obj a ⊗ c) b d).hom ≫
            P.map (𝟙 (F.obj a ⊗ c) ×ₘ (λ_ ((K'.obj b).1 ⊗ d)).inv) := by
    rw [← h, Functor.Monoidal.μ_δ_assoc]
  change H.obj a ◁ m ≫ _ = _
  simp only [absorbLeft_hom, Category.assoc]
  rw [whisker_exchange_assoc, reassoc_of% h']
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (map_regroup P (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)))
  · exact (Category.id_comp _).symm
  · exact (Category.comp_id _).symm
  · exact Category.comp_id _
  · exact (λ_ _).inv_hom_id

variable [H.Monoidal] [F.Monoidal]

/-- The absorption into the first factor respects tensor products. -/
theorem absorbLeft_assoc
    (hl : ∀ a a', μ H a a' ≫ (l (a ⊗ a')).hom = ((l a).hom ⊗ₘ (l a').hom) ≫
      μ P (F.obj a, 𝟙_ D) (F.obj a', 𝟙_ D) ≫ P.map (μ F a a' ×ₘ (λ_ (𝟙_ D)).hom))
    (a a' : E) (c : C) (d : D) :
    (absorbLeft P l (a ⊗ a') c d).hom ≫
        P.map ((δ F a a' ▷ c ≫ (α_ (F.obj a) (F.obj a') c).hom) ×ₘ 𝟙 d) =
      (δ H a a' ▷ P.obj (c, d) ≫ (α_ _ _ _).hom) ≫
        H.obj a ◁ (absorbLeft P l a' c d).hom ≫
          (absorbLeft P l a (F.obj a' ⊗ c) d).hom := by
  let y : C × D := (F.obj a, 𝟙_ D)
  let y' : C × D := (F.obj a', 𝟙_ D)
  let z : C × D := (c, d)
  have hl' : (l (a ⊗ a')).hom = δ H a a' ≫ ((l a).hom ⊗ₘ (l a').hom) ≫
      μ P y y' ≫ P.map (μ F a a' ×ₘ (λ_ (𝟙_ D)).hom) := by
    rw [← hl a a', Functor.Monoidal.δ_μ_assoc]
  simp only [absorbLeft_hom, hl', MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, ← P.map_comp]
  refine congrArg (_ ≫ ·) ?_
  change _ ▷ P.obj z ≫ μ P y y' ▷ P.obj z ≫ P.map _ ▷ P.obj z ≫ μ P _ z ≫ _ =
    _ ≫ _ ≫ H.obj a ◁ μ P y' z ≫ _ ≫ _ ▷ _ ≫ μ P y _ ≫ _
  have hassoc : μ P y y' ▷ P.obj z ≫ μ P (y ⊗ y') z = (α_ _ _ _).hom ≫
      P.obj y ◁ μ P y' z ≫ μ P y (y' ⊗ z) ≫ P.map (α_ y y' z).inv := by
    rw [← Functor.LaxMonoidal.associativity_assoc, ← P.map_comp, Iso.hom_inv_id, P.map_id,
      Category.comp_id]
  rw [μ_natural_left_assoc, ← P.map_comp, reassoc_of% hassoc,
    whisker_exchange_assoc (l a).hom (P.map _), whisker_exchange_assoc (l a).hom (μ P y' z),
    μ_natural_right_assoc]
  simp only [← P.map_comp]
  rw [tensorHom_def', comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← associator_naturality_middle_assoc]
  congr 5
  refine congrArg P.map (Prod.ext ?_ ?_)
  · change (α_ _ _ c).inv ≫ μ F a a' ▷ c ≫ 𝟙 _ ≫ δ F a a' ▷ c ≫ (α_ _ _ c).hom = _ ◁ 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, ← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ]
    simp
  · change (α_ _ _ d).inv ≫ (λ_ (𝟙_ D)).hom ▷ d ≫ (λ_ d).hom ≫ 𝟙 d =
      𝟙_ D ◁ (λ_ d).hom ≫ (λ_ d).hom
    monoidal

/-- The absorption into the first factor respects units. -/
theorem absorbLeft_unit
    (hl : ε H ≫ (l (𝟙_ E)).hom = ε P ≫ P.map (ε F ×ₘ 𝟙 (𝟙_ D))) (c : C) (d : D) :
    (absorbLeft P l (𝟙_ E) c d).hom ≫ P.map ((η F ▷ c ≫ (λ_ c).hom) ×ₘ 𝟙 d) =
      η H ▷ P.obj (c, d) ≫ (λ_ (P.obj (c, d))).hom := by
  have hl' : (l (𝟙_ E)).hom = η H ≫ ε P ≫ P.map (ε F ×ₘ 𝟙 (𝟙_ D)) := by
    rw [← hl, Functor.Monoidal.η_ε_assoc]
  simp only [absorbLeft_hom, hl', comp_whiskerRight, Category.assoc, ← P.map_comp]
  rw [μ_natural_left_assoc, ← P.map_comp, Functor.LaxMonoidal.left_unitality P (c, d)]
  congr 4
  refine Prod.ext ?_ ?_
  · change ε F ▷ c ≫ 𝟙 _ ≫ η F ▷ c ≫ (λ_ c).hom = (λ_ c).hom
    rw [Category.id_comp, ← comp_whiskerRight_assoc, Functor.Monoidal.ε_η]
    simp
  · change 𝟙 _ ▷ d ≫ (λ_ d).hom ≫ 𝟙 d = (λ_ d).hom
    simp

end Left

end Canon
