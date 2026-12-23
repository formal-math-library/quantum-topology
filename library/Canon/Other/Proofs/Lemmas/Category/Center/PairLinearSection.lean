import Canon.Other.Proofs.Lemmas.Category.Center.BimoduleSection
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso

/-!
# Sections of transformations to the identity, linear for pairs of objects

An endofunctor that commutes coherently with tensoring by pairs, one object on each side, commutes
with tensoring on either side. If morphisms of the centre to the unit object with a section in
the category have one in the centre, a transformation from it to the identity that commutes with
pairs has a section that commutes with pairs as soon as it has one at the unit.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.6.
-/

open CategoryTheory MonoidalCategory

namespace Canon.DrinfeldCenter

universe w v u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction

section Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The rebracketing for two pairs acting one after the other. -/
abbrev pairAssoc (a a' b b' x : C) :
    ((a ⊗ a') ⊗ x) ⊗ (b' ⊗ b) ≅ (a ⊗ ((a' ⊗ x) ⊗ b')) ⊗ b :=
  (α_ ((a ⊗ a') ⊗ x) b' b).symm ≪≫
    whiskerRightIso (whiskerRightIso (α_ a a' x) b' ≪≫ α_ a (a' ⊗ x) b') b

end Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An endofunctor that commutes coherently with tensoring by pairs is linear on both sides,
compatibly, and its comparisons at a pair are the two one-sided ones one after the other. -/
theorem exists_bilinearStructure (G : C ⥤ C)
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
    ∃ (_ : G.LeftLinear C) (_ : G.RightLinear C),
      (∀ a x, leftComparison G a x =
        (ρ_ (a ⊗ G.obj x)).inv ≫ (Θ a (𝟙_ C) x).hom ≫ G.map (ρ_ (a ⊗ x)).hom) ∧
      (∀ x b, rightComparison G x b =
        (λ_ (G.obj x)).inv ▷ b ≫ (Θ (𝟙_ C) b x).hom ≫ G.map ((λ_ x).hom ▷ b)) ∧
      (∀ a x b, leftComparison G a x ▷ b ≫ rightComparison G (a ⊗ x) b ≫ G.map (α_ a x b).hom =
        (α_ a (G.obj x) b).hom ≫ a ◁ rightComparison G x b ≫ leftComparison G a (x ⊗ b)) ∧
      ∀ a b x, (Θ a b x).hom = leftComparison G a x ▷ b ≫ rightComparison G (a ⊗ x) b := by
  let l (a x : C) : a ⊗ G.obj x ≅ G.obj (a ⊗ x) :=
    (ρ_ (a ⊗ G.obj x)).symm ≪≫ Θ a (𝟙_ C) x ≪≫ G.mapIso (ρ_ (a ⊗ x))
  let t (x b : C) : G.obj x ⊗ b ≅ G.obj (x ⊗ b) :=
    whiskerRightIso (λ_ (G.obj x)).symm b ≪≫ Θ (𝟙_ C) b x ≪≫
      G.mapIso (whiskerRightIso (λ_ x) b)
  have hl : ∀ a x, (l a x).hom =
      (ρ_ (a ⊗ G.obj x)).inv ≫ (Θ a (𝟙_ C) x).hom ≫ G.map (ρ_ (a ⊗ x)).hom := fun _ _ ↦ rfl
  have ht : ∀ x b, (t x b).hom =
      (λ_ (G.obj x)).inv ▷ b ≫ (Θ (𝟙_ C) b x).hom ≫ G.map ((λ_ x).hom ▷ b) := fun _ _ ↦ rfl
  have split : ∀ {A B : C} (a a' b b' x : C) (f : A ≅ a ⊗ a') (g : B ≅ b' ⊗ b) {y : C}
      (h : (a' ⊗ x) ⊗ b' ≅ y),
      (Θ A B x).hom = (f.hom ▷ G.obj x) ▷ B ≫ ((a ⊗ a') ⊗ G.obj x) ◁ g.hom ≫
        (pairAssoc a a' b b' (G.obj x)).hom ≫ (a ◁ (Θ a' b' x).hom) ▷ b ≫
          (a ◁ G.map h.hom) ▷ b ≫ (Θ a b y).hom ≫
            G.map ((a ◁ h.inv) ▷ b ≫ (pairAssoc a a' b b' x).inv ≫
              ((a ⊗ a') ⊗ x) ◁ g.inv ≫ (f.inv ▷ x) ▷ B) := by
    intro A B a a' b b' x f g y h
    rw [reassoc_of% hΘ₃, ← G.map_comp, ← comp_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, ← reassoc_of% hΘ₄, ← G.map_comp,
      Iso.hom_inv_id_assoc, reassoc_of% hΘ₂, ← G.map_comp, reassoc_of% hΘ₁, ← G.map_comp]
    simp
  have hK₁ : ∀ a b x, (Θ a b x).hom = (l a x).hom ▷ b ≫ (t (a ⊗ x) b).hom := fun a b x ↦ by
    rw [split (𝟙_ C) a b (𝟙_ C) x (λ_ a).symm (λ_ b).symm (ρ_ (a ⊗ x)), hl, ht]
    have h : (𝟙_ C ◁ (ρ_ (a ⊗ x)).inv) ▷ b ≫ (pairAssoc (𝟙_ C) a b (𝟙_ C) x).inv ≫
        ((𝟙_ C ⊗ a) ⊗ x) ◁ (λ_ b).symm.inv ≫ ((λ_ a).symm.inv ▷ x) ▷ b =
          (λ_ (a ⊗ x)).hom ▷ b := by
      simp only [pairAssoc, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]; monoidal
    rw [h]
    simp only [pairAssoc, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    monoidal
  have hK₂ : ∀ a b x, (Θ a b x).hom =
      (α_ a (G.obj x) b).hom ≫ a ◁ (t x b).hom ≫ (l a (x ⊗ b)).hom ≫
        G.map (α_ a x b).inv := fun a b x ↦ by
    rw [split a (𝟙_ C) (𝟙_ C) b x (ρ_ a).symm (ρ_ b).symm (whiskerRightIso (λ_ x) b), hl, ht]
    simp only [Category.assoc, ← G.map_comp]
    have h : (a ◁ (whiskerRightIso (λ_ x) b).inv) ▷ (𝟙_ C) ≫
        (pairAssoc a (𝟙_ C) (𝟙_ C) b x).inv ≫
          ((a ⊗ 𝟙_ C) ⊗ x) ◁ (ρ_ b).symm.inv ≫ ((ρ_ a).symm.inv ▷ x) ▷ b =
        (ρ_ (a ⊗ x ⊗ b)).hom ≫ (α_ a x b).inv := by
      simp only [pairAssoc, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]; monoidal
    rw [h]
    simp only [pairAssoc, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    monoidal
  have hmid : ∀ a x b : C, (l a x).hom ▷ b ≫ (t (a ⊗ x) b).hom ≫ G.map (α_ a x b).hom =
      (α_ a (G.obj x) b).hom ≫ a ◁ (t x b).hom ≫ (l a (x ⊗ b)).hom := fun a x b ↦ by
    rw [← Category.assoc, ← hK₁, hK₂]
    simp [← G.map_comp]
  let hL : G.LeftLinear C := leftLinearOfIso l
    (fun {a a'} f x ↦ by
      change f ▷ G.obj x ≫ (l a' x).hom = (l a x).hom ≫ G.map (f ▷ x)
      rw [hl, hl, rightUnitor_inv_naturality_assoc, reassoc_of% hΘ₁]
      simp only [Category.assoc, ← G.map_comp, rightUnitor_naturality])
    (fun a {x x'} f ↦ by
      change a ◁ G.map f ≫ (l a x').hom = (l a x).hom ≫ G.map (a ◁ f)
      rw [hl, hl, rightUnitor_inv_naturality_assoc, reassoc_of% hΘ₃]
      simp only [Category.assoc, ← G.map_comp, rightUnitor_naturality])
    (fun a a' x ↦ by
      change (l (a ⊗ a') x).hom ≫ G.map (α_ a a' x).hom =
        (α_ a a' (G.obj x)).hom ≫ a ◁ (l a' x).hom ≫ (l a (a' ⊗ x)).hom
      rw [hl, hl, hl, split a a' (𝟙_ C) (𝟙_ C) x (Iso.refl _) (λ_ (𝟙_ C)).symm
        (ρ_ (a' ⊗ x))]
      simp only [Category.assoc, ← G.map_comp]
      have h : (a ◁ (ρ_ (a' ⊗ x)).inv) ▷ (𝟙_ C) ≫ (pairAssoc a a' (𝟙_ C) (𝟙_ C) x).inv ≫
          ((a ⊗ a') ⊗ x) ◁ (λ_ (𝟙_ C)).symm.inv ≫ ((Iso.refl (a ⊗ a')).inv ▷ x) ▷ (𝟙_ C) ≫
            (ρ_ ((a ⊗ a') ⊗ x)).hom ≫ (α_ a a' x).hom = (ρ_ (a ⊗ a' ⊗ x)).hom := by
        simp only [pairAssoc, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Iso.refl_inv]
        monoidal
      rw [h]
      simp only [pairAssoc, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.refl_hom]
      monoidal)
    (fun x ↦ by
      change (λ_ (G.obj x)).hom = (l (𝟙_ C) x).hom ≫ G.map (λ_ x).hom
      rw [hl]
      simp only [Category.assoc, ← G.map_comp, hΘ₅, Iso.inv_hom_id_assoc])
  let hR : G.RightLinear C := rightLinearOfIso t
    (fun x {b b'} g ↦ by
      change G.obj x ◁ g ≫ (t x b').hom = (t x b).hom ≫ G.map (x ◁ g)
      rw [ht, ht, whisker_exchange_assoc, reassoc_of% hΘ₂]
      simp only [Category.assoc, ← G.map_comp, whisker_exchange])
    (fun {x x'} f b ↦ by
      change G.map f ▷ b ≫ (t x' b).hom = (t x b).hom ≫ G.map (f ▷ b)
      rw [ht, ht, ← comp_whiskerRight_assoc, leftUnitor_inv_naturality, comp_whiskerRight_assoc,
        reassoc_of% hΘ₃]
      simp only [Category.assoc, ← G.map_comp, ← comp_whiskerRight, leftUnitor_naturality])
    (fun x b b' ↦ by
      change (t x (b ⊗ b')).hom ≫ G.map (α_ x b b').inv =
        (α_ (G.obj x) b b').inv ≫ (t x b).hom ▷ b' ≫ (t (x ⊗ b) b').hom
      rw [ht, ht, ht, split (𝟙_ C) (𝟙_ C) b' b x (λ_ (𝟙_ C)).symm (Iso.refl _)
        (whiskerRightIso (λ_ x) b)]
      simp only [Category.assoc, ← G.map_comp]
      have h : (𝟙_ C ◁ (whiskerRightIso (λ_ x) b).inv) ▷ b' ≫
          (pairAssoc (𝟙_ C) (𝟙_ C) b' b x).inv ≫
            ((𝟙_ C ⊗ 𝟙_ C) ⊗ x) ◁ (Iso.refl (b ⊗ b')).inv ≫
              ((λ_ (𝟙_ C)).symm.inv ▷ x) ▷ (b ⊗ b') ≫ (λ_ x).hom ▷ (b ⊗ b') ≫
                (α_ x b b').inv = (λ_ (x ⊗ b)).hom ▷ b' := by
        simp only [pairAssoc, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Iso.refl_inv]
        monoidal
      rw [h]
      simp only [pairAssoc, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.refl_hom]
      monoidal)
    (fun x ↦ by
      change (ρ_ (G.obj x)).hom = (t x (𝟙_ C)).hom ≫ G.map (ρ_ x).hom
      rw [ht]
      simp only [Category.assoc, ← G.map_comp]
      rw [show (λ_ x).hom ▷ 𝟙_ C ≫ (ρ_ x).hom = (ρ_ (𝟙_ C ⊗ x)).hom ≫ (λ_ x).hom by monoidal,
        hΘ₅]
      monoidal)
  exact ⟨hL, hR, hl, ht, hmid, hK₁⟩

/-- If split morphisms of the centre to the unit object split in the centre, a transformation to
the identity that commutes with pairs has a section that commutes with pairs, if it has a section
at the unit. -/
theorem exists_pairLinear_section (G : C ⥤ C)
    (hsec : ∀ {Z : DrinfeldCenter C} (p : Z ⟶ 𝟙_ (DrinfeldCenter C)) (r : 𝟙_ C ⟶ Z.1),
      r ≫ p.f = 𝟙 (𝟙_ C) → ∃ t : 𝟙_ (DrinfeldCenter C) ⟶ Z, t ≫ p = 𝟙 _)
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
      (ρ_ (𝟙_ C ⊗ G.obj x)).hom ≫ (λ_ (G.obj x)).hom)
    (ε : G ⟶ 𝟭 C) (hε : ∀ a b x : C, (Θ a b x).hom ≫ ε.app ((a ⊗ x) ⊗ b) = (a ◁ ε.app x) ▷ b)
    (r : 𝟙_ C ⟶ G.obj (𝟙_ C)) (hr : r ≫ ε.app (𝟙_ C) = 𝟙 _) :
    ∃ δ : 𝟭 C ⟶ G, δ ≫ ε = 𝟙 _ ∧
      ∀ a b x : C, δ.app ((a ⊗ x) ⊗ b) = (a ◁ δ.app x) ▷ b ≫ (Θ a b x).hom := by
  obtain ⟨_, _, hl, ht, hmid, hK₁⟩ := exists_bilinearStructure G Θ hΘ₁ hΘ₂ hΘ₃ hΘ₄ hΘ₅
  have hnat : ∀ {y y' : C} (f : y ⟶ y'), G.map f ≫ ε.app y' = ε.app y ≫ f := fun f ↦
    ε.naturality f
  have hεl : ∀ a x : C, leftComparison G a x ≫ ε.app (a ⊗ x) = a ◁ ε.app x := fun a x ↦ by
    rw [hl, Category.assoc, Category.assoc, hnat, reassoc_of% hε]
    exact (congrArg (_ ≫ ·) (rightUnitor_naturality _)).trans (Iso.inv_hom_id_assoc _ _)
  have hεr : ∀ x b : C, rightComparison G x b ≫ ε.app (x ⊗ b) = ε.app x ▷ b := fun x b ↦ by
    rw [ht, Category.assoc, Category.assoc, hnat, reassoc_of% hε, ← comp_whiskerRight,
      ← comp_whiskerRight, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  obtain ⟨δ, hδ, hδl, hδr⟩ := exists_bilinear_section G hsec hmid ε hεl hεr r hr
  refine ⟨δ, hδ, fun a b x ↦ ?_⟩
  rw [hδr, hδl, comp_whiskerRight_assoc, hK₁]

end Canon.DrinfeldCenter
