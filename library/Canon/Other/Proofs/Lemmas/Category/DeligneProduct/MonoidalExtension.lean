import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal structures extended along a base

Let `b : E ⥤ P` be a monoidal functor along which natural transformations of the admissible
functors out of `P` extend uniquely, admissibility being stable under tensoring on either side,
before and after. Then an admissible functor on `P` whose restriction is isomorphic to a monoidal
functor is itself monoidal, compatibly with that isomorphism.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.16.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] {P : Type u₂} [Category.{v₂} P]
  [MonoidalCategory P] {W : Type u₃} [Category.{v₃} W] [MonoidalCategory W]
  {b : E ⥤ P} {Adm : (P ⥤ W) → Prop}
  (hb : ∀ F G : P ⥤ W, Adm F → Adm G →
    Function.Bijective fun η : F ⟶ G ↦ Functor.whiskerLeft b η)
include hb

omit [MonoidalCategory E] [MonoidalCategory P] [MonoidalCategory W] in
/-- Natural families out of admissible functors which agree on the base are equal. -/
theorem app_eq_of_bijective {F G : P ⥤ W} (hF : Adm F) (hG : Adm G) (f g : ∀ p, F.obj p ⟶ G.obj p)
    (hf : ∀ {p q} (u : p ⟶ q), F.map u ≫ f q = f p ≫ G.map u)
    (hg : ∀ {p q} (u : p ⟶ q), F.map u ≫ g q = g p ≫ G.map u)
    (h : ∀ x, f (b.obj x) = g (b.obj x)) (p : P) : f p = g p :=
  congr_app ((hb F G hF hG).1 (a₁ := ⟨f, fun _ _ u ↦ hf u⟩) (a₂ := ⟨g, fun _ _ u ↦ hg u⟩)
    (NatTrans.ext (funext h))) p

omit [MonoidalCategory E] [MonoidalCategory P] [MonoidalCategory W] in
/-- An isomorphism on the base between admissible functors extends. -/
theorem exists_natIso_of_bijective {F G : P ⥤ W} (hF : Adm F) (hG : Adm G)
    (θ : ∀ x, F.obj (b.obj x) ≅ G.obj (b.obj x))
    (hθ : ∀ {x y} (f : x ⟶ y), F.map (b.map f) ≫ (θ y).hom = (θ x).hom ≫ G.map (b.map f)) :
    ∃ η : F ≅ G, ∀ x, η.hom.app (b.obj x) = (θ x).hom := by
  let θ' : b ⋙ F ≅ b ⋙ G := NatIso.ofComponents θ hθ
  obtain ⟨η, hη⟩ := (hb F G hF hG).2 θ'.hom
  obtain ⟨η', hη'⟩ := (hb G F hG hF).2 θ'.inv
  refine ⟨⟨η, η', (hb F F hF hF).1 (NatTrans.ext (funext fun x ↦ ?_)),
    (hb G G hG hG).1 (NatTrans.ext (funext fun x ↦ ?_))⟩, fun x ↦ congr_app hη x⟩
  · change η.app (b.obj x) ≫ η'.app (b.obj x) = 𝟙 _
    rw [show η.app (b.obj x) = _ from congr_app hη x,
        show η'.app (b.obj x) = _ from congr_app hη' x]
    exact (θ x).hom_inv_id
  · change η'.app (b.obj x) ≫ η.app (b.obj x) = 𝟙 _
    rw [show η.app (b.obj x) = _ from congr_app hη x,
        show η'.app (b.obj x) = _ from congr_app hη' x]
    exact (θ x).inv_hom_id

variable [b.Monoidal] {T : P ⥤ W} (hT : Adm T)
  (hpre : ∀ (F : P ⥤ W) (A : P), Adm F → Adm (tensorLeft A ⋙ F) ∧ Adm (tensorRight A ⋙ F))
  (hpost : ∀ (F : P ⥤ W) (A : P), Adm F →
    Adm (F ⋙ tensorLeft (T.obj A)) ∧ Adm (F ⋙ tensorRight (T.obj A)))
  {Φ : E ⥤ W} [Φ.Monoidal] (τ : b ⋙ T ≅ Φ)
include hT hpre hpost

/-- An admissible functor restricting to a monoidal one is monoidal. -/
theorem exists_monoidal_extension :
    ∃ _ : T.Monoidal, NatTrans.IsMonoidal τ.hom := by
  let M' : (b ⋙ T).Monoidal := Functor.Monoidal.transport τ.symm
  let μ' := fun x y ↦ @Functor.Monoidal.μIso _ _ _ _ _ _ (b ⋙ T) M' x y
  let ε' := @Functor.Monoidal.εIso _ _ _ _ _ _ (b ⋙ T) M'
  let θ : ∀ x y, T.obj (b.obj x) ⊗ T.obj (b.obj y) ≅ T.obj (b.obj x ⊗ b.obj y) := fun x y ↦
    μ' x y ≪≫ T.mapIso (Functor.Monoidal.μIso b x y).symm
  have hθl : ∀ {x x'} (f : x ⟶ x') y, T.map (b.map f) ▷ T.obj (b.obj y) ≫ (θ x' y).hom =
      (θ x y).hom ≫ T.map (b.map f ▷ b.obj y) := fun {x x'} f y ↦ by
    change _ ≫ (μ' x' y).hom ≫ T.map (δ b x' y) = ((μ' x y).hom ≫ T.map (δ b x y)) ≫ _
    rw [Category.assoc, ← T.map_comp, δ_natural_left, T.map_comp]
    exact μ_natural_left_assoc (b ⋙ T) f y _
  have hθr : ∀ x {y y'} (g : y ⟶ y'), T.obj (b.obj x) ◁ T.map (b.map g) ≫ (θ x y').hom =
      (θ x y).hom ≫ T.map (b.obj x ◁ b.map g) := fun x {y y'} g ↦ by
    change _ ≫ (μ' x y').hom ≫ T.map (δ b x y') = ((μ' x y).hom ≫ T.map (δ b x y)) ≫ _
    rw [Category.assoc, ← T.map_comp, δ_natural_right, T.map_comp]
    exact μ_natural_right_assoc (b ⋙ T) x g _
  choose η₁ hη₁ using fun x ↦ exists_natIso_of_bijective hb (hpost T (b.obj x) hT).1
    (hpre T (b.obj x) hT).1 (fun y ↦ θ x y) (fun g ↦ hθr x g)
  have hη₁l : ∀ {x x'} (f : x ⟶ x') (B : P), T.map (b.map f) ▷ T.obj B ≫ (η₁ x').hom.app B =
      (η₁ x).hom.app B ≫ T.map (b.map f ▷ B) := fun {x x'} f B ↦
    app_eq_of_bijective hb (hpost T (b.obj x) hT).1 (hpre T (b.obj x') hT).1
      (fun B ↦ T.map (b.map f) ▷ T.obj B ≫ (η₁ x').hom.app B)
      (fun B ↦ (η₁ x).hom.app B ≫ T.map (b.map f ▷ B))
      (fun {B B'} u ↦ by
        change T.obj (b.obj x) ◁ T.map u ≫ _ = _
        rw [whisker_exchange_assoc, Category.assoc]
        exact congrArg (_ ≫ ·) ((η₁ x').hom.naturality u))
      (fun {B B'} u ↦ by
        refine ((η₁ x).hom.naturality_assoc u _).trans ?_
        change _ ≫ T.map (b.obj x ◁ u) ≫ _ = (_ ≫ _) ≫ T.map (b.obj x' ◁ u)
        rw [Category.assoc, ← T.map_comp, ← T.map_comp, whisker_exchange])
      (fun y ↦ by rw [hη₁, hη₁]; exact hθl f y) B
  choose η₂ hη₂ using fun B ↦ exists_natIso_of_bijective hb (hpost T B hT).2 (hpre T B hT).2
    (fun x ↦ (η₁ x).app B) (fun f ↦ hη₁l f B)
  let m : ∀ A B, T.obj A ⊗ T.obj B ≅ T.obj (A ⊗ B) := fun A B ↦ (η₂ B).app A
  have hml : ∀ {A A' : P} (f : A ⟶ A') (B : P), T.map f ▷ T.obj B ≫ (m A' B).hom =
      (m A B).hom ≫ T.map (f ▷ B) := fun f B ↦ (η₂ B).hom.naturality f
  have hmr : ∀ (A : P) {B B' : P} (g : B ⟶ B'), T.obj A ◁ T.map g ≫ (m A B').hom =
      (m A B).hom ≫ T.map (A ◁ g) := fun A {B B'} g ↦
    app_eq_of_bijective hb (hpost T B hT).2 (hpre T B' hT).2
      (fun A ↦ T.obj A ◁ T.map g ≫ (m A B').hom) (fun A ↦ (m A B).hom ≫ T.map (A ◁ g))
      (fun {A A'} u ↦ by
        change T.map u ▷ T.obj B ≫ _ = _
        rw [← whisker_exchange_assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (hml u B'))
      (fun {A A'} u ↦ by
        refine (reassoc_of% (hml u B)) _ |>.trans ?_
        change _ = (_ ≫ _) ≫ T.map (u ▷ B')
        rw [Category.assoc, ← T.map_comp, ← T.map_comp, whisker_exchange])
      (fun x ↦ by
        change _ ≫ (η₂ B').hom.app (b.obj x) = (η₂ B).hom.app (b.obj x) ≫ _
        rw [hη₂, hη₂]
        exact (η₁ x).hom.naturality g) A
  have hm : ∀ x y, (m (b.obj x) (b.obj y)).hom = (μ' x y).hom ≫ T.map (δ b x y) := fun x y ↦ by
    change (η₂ (b.obj y)).hom.app (b.obj x) = _
    rw [hη₂]
    exact hη₁ x y
  -- both sides of associativity are natural in the three variables
  let L := fun A B C : P ↦ (m A B).hom ▷ T.obj C ≫ (m (A ⊗ B) C).hom ≫ T.map (α_ A B C).hom
  let R := fun A B C : P ↦ (α_ (T.obj A) (T.obj B) (T.obj C)).hom ≫ T.obj A ◁ (m B C).hom ≫
    (m A (B ⊗ C)).hom
  have L₁ : ∀ {A A' : P} (f : A ⟶ A') (B C : P),
      (T.map f ▷ T.obj B) ▷ T.obj C ≫ L A' B C = L A B C ≫ T.map (f ▷ (B ⊗ C)) :=
    fun f B C ↦ by
      simp only [L, Category.assoc]
      rw [← comp_whiskerRight_assoc, hml, comp_whiskerRight_assoc, reassoc_of% hml,
        ← T.map_comp, ← T.map_comp, associator_naturality_left]
  have R₁ : ∀ {A A' : P} (f : A ⟶ A') (B C : P),
      (T.map f ▷ T.obj B) ▷ T.obj C ≫ R A' B C = R A B C ≫ T.map (f ▷ (B ⊗ C)) :=
    fun f B C ↦ by
      simp only [R, Category.assoc]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, hml]
  have L₂ : ∀ (A : P) {B B' : P} (g : B ⟶ B') (C : P),
      (T.obj A ◁ T.map g) ▷ T.obj C ≫ L A B' C = L A B C ≫ T.map (A ◁ (g ▷ C)) :=
    fun A _ _ g C ↦ by
      simp only [L, Category.assoc]
      rw [← comp_whiskerRight_assoc, hmr, comp_whiskerRight_assoc, reassoc_of% hml,
        ← T.map_comp, ← T.map_comp, associator_naturality_middle]
  have R₂ : ∀ (A : P) {B B' : P} (g : B ⟶ B') (C : P),
      (T.obj A ◁ T.map g) ▷ T.obj C ≫ R A B' C = R A B C ≫ T.map (A ◁ (g ▷ C)) :=
    fun A _ _ g C ↦ by
      simp only [R, Category.assoc]
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hml,
        MonoidalCategory.whiskerLeft_comp_assoc, hmr]
  have L₃ : ∀ (A B : P) {C C' : P} (h : C ⟶ C'),
      (T.obj A ⊗ T.obj B) ◁ T.map h ≫ L A B C' = L A B C ≫ T.map (A ◁ (B ◁ h)) :=
    fun A B _ _ h ↦ by
      simp only [L, Category.assoc]
      rw [whisker_exchange_assoc, reassoc_of% hmr, ← T.map_comp, ← T.map_comp,
        associator_naturality_right]
  have R₃ : ∀ (A B : P) {C C' : P} (h : C ⟶ C'),
      (T.obj A ⊗ T.obj B) ◁ T.map h ≫ R A B C' = R A B C ≫ T.map (A ◁ (B ◁ h)) :=
    fun A B _ _ h ↦ by
      simp only [R, Category.assoc]
      rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hmr,
        MonoidalCategory.whiskerLeft_comp_assoc, hmr]
  have hassoc : ∀ A B C, L A B C = R A B C := by
    intro A B C
    refine app_eq_of_bijective hb
      (hpost _ C (hpost T B hT).2).2 (hpre T (B ⊗ C) hT).2
      (fun A ↦ L A B C) (fun A ↦ R A B C) (fun u ↦ L₁ u B C) (fun u ↦ R₁ u B C) (fun a ↦ ?_) A
    refine app_eq_of_bijective hb (hpost _ C (hpost T (b.obj a) hT).1).2
      (hpre _ C (hpre T (b.obj a) hT).1).2 (fun B ↦ L (b.obj a) B C) (fun B ↦ R (b.obj a) B C)
      (fun u ↦ L₂ (b.obj a) u C) (fun u ↦ R₂ (b.obj a) u C) (fun c ↦ ?_) B
    have hR : Adm (tensorLeft (b.obj c) ⋙ tensorLeft (b.obj a) ⋙ T) :=
      (hpre _ (b.obj c) (hpre T (b.obj a) hT).1).1
    have hL : Adm ((T ⋙ tensorLeft (T.obj (b.obj c))) ⋙ tensorLeft (T.obj (b.obj a))) :=
      (hpost _ (b.obj a) (hpost T (b.obj c) hT).1).1
    rw [← cancel_epi (α_ (T.obj (b.obj a)) (T.obj (b.obj c)) (T.obj C)).inv]
    refine app_eq_of_bijective hb hL hR (fun C ↦ (α_ _ _ _).inv ≫ L (b.obj a) (b.obj c) C)
      (fun C ↦ (α_ _ _ _).inv ≫ R (b.obj a) (b.obj c) C) (fun u ↦ ?_) (fun u ↦ ?_) (fun e ↦ ?_) C
    · change _ ◁ (_ ◁ T.map u) ≫ _ = _
      rw [associator_inv_naturality_right_assoc, L₃]
      exact (Category.assoc _ _ _).symm
    · change _ ◁ (_ ◁ T.map u) ≫ _ = _
      rw [associator_inv_naturality_right_assoc, R₃]
      exact (Category.assoc _ _ _).symm
    refine congrArg ((α_ _ _ _).inv ≫ ·) ?_
    simp only [L, R]
    rw [hm a c, comp_whiskerRight_assoc, reassoc_of% hml, hm, hm, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [hmr (b.obj a) (δ b c e), hm, ← T.map_comp, ← T.map_comp, Category.assoc, ← T.map_comp,
      Functor.OplaxMonoidal.associativity b a c e, T.map_comp]
    exact Functor.LaxMonoidal.associativity_assoc (b ⋙ T) a c e _
  let e := ε' ≪≫ T.mapIso (Functor.Monoidal.εIso b).symm
  have hlu : ∀ A, (λ_ (T.obj A)).hom = e.hom ▷ T.obj A ≫ (m (𝟙_ P) A).hom ≫ T.map (λ_ A).hom := by
    intro A
    rw [← cancel_epi (e.inv ▷ T.obj A), inv_hom_whiskerRight_assoc]
    refine app_eq_of_bijective hb (hpost T (𝟙_ P) hT).1 hT
      (fun A ↦ e.inv ▷ T.obj A ≫ (λ_ (T.obj A)).hom)
      (fun A ↦ (m (𝟙_ P) A).hom ≫ T.map (λ_ A).hom) (fun u ↦ ?_) (fun u ↦ ?_) (fun y ↦ ?_) A
    · change _ ◁ T.map u ≫ _ = _
      rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
    · change _ ◁ T.map u ≫ _ = _
      rw [reassoc_of% hmr, ← T.map_comp, leftUnitor_naturality, T.map_comp, Category.assoc]
    rw [← cancel_epi (e.hom ▷ T.obj (b.obj y)), hom_inv_whiskerRight_assoc]
    change _ = (ε'.hom ≫ T.map (η b)) ▷ _ ≫ _ ≫ _
    rw [comp_whiskerRight_assoc, reassoc_of% hml, hm, Category.assoc, ← T.map_comp, ← T.map_comp,
      ← Functor.Monoidal.map_leftUnitor]
    exact Functor.LaxMonoidal.left_unitality (b ⋙ T) y
  have hru : ∀ A, (ρ_ (T.obj A)).hom = T.obj A ◁ e.hom ≫ (m A (𝟙_ P)).hom ≫ T.map (ρ_ A).hom := by
    intro A
    rw [← cancel_epi (T.obj A ◁ e.inv), whiskerLeft_inv_hom_assoc]
    refine app_eq_of_bijective hb (hpost T (𝟙_ P) hT).2 hT
      (fun A ↦ T.obj A ◁ e.inv ≫ (ρ_ (T.obj A)).hom)
      (fun A ↦ (m A (𝟙_ P)).hom ≫ T.map (ρ_ A).hom) (fun u ↦ ?_) (fun u ↦ ?_) (fun x ↦ ?_) A
    · change T.map u ▷ _ ≫ _ = _
      rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
    · change T.map u ▷ _ ≫ _ = _
      rw [reassoc_of% hml, ← T.map_comp, rightUnitor_naturality, T.map_comp, Category.assoc]
    rw [← cancel_epi (T.obj (b.obj x) ◁ e.hom), whiskerLeft_hom_inv_assoc]
    change _ = _ ◁ (ε'.hom ≫ T.map (η b)) ≫ _ ≫ _
    rw [MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hmr, hm, Category.assoc,
      ← T.map_comp, ← T.map_comp, ← Functor.Monoidal.map_rightUnitor]
    exact Functor.LaxMonoidal.right_unitality (b ⋙ T) x
  let hM : T.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := e
      μIso := m
      μIso_hom_natural_left := fun f B ↦ hml f B
      μIso_hom_natural_right := fun A g ↦ hmr A g
      associativity := hassoc
      left_unitality := hlu
      right_unitality := hru }
  refine ⟨hM, ⟨?_, fun x y ↦ ?_⟩⟩
  · change ((ε'.hom ≫ T.map (η b)) ≫ T.map (ε b)) ≫ τ.hom.app _ = _
    rw [Category.assoc ε'.hom, ← T.map_comp, Functor.Monoidal.η_ε, T.map_id]
    erw [Category.comp_id]
    change (ε Φ ≫ τ.inv.app _) ≫ τ.hom.app _ = _
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  · change ((m (b.obj x) (b.obj y)).hom ≫ T.map (μ b x y)) ≫ τ.hom.app _ = _
    rw [hm, Category.assoc (μ' x y).hom, ← T.map_comp, Functor.Monoidal.δ_μ, T.map_id]
    erw [Category.comp_id]
    change ((τ.hom.app x ⊗ₘ τ.hom.app y) ≫ μ Φ x y ≫ τ.inv.app (x ⊗ y)) ≫ τ.hom.app _ = _
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end Canon
