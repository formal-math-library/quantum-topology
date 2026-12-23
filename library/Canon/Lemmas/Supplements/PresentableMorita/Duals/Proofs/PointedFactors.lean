import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointedAdjunctions

/-!
# Comparisons of composites and their factorisations

A pseudofunctor compares the image of a composite with the composite of the images.  These are the
equations between such comparisons that right adjoints of arrows with points need.

## Main results

* `Supplements.map₂_comp_comp_over`: the image of a composite of compared factors.
* `Supplements.whiskerRight_factor`, `Supplements.whiskerLeft_factor`: factorisations through
  generators.
* `Supplements.universal_factor`: factorisations through universal arrows.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Supplements

variable {B C : Type*} [Bicategory B] [Bicategory C] {π : Pseudofunctor B C} {a b c : B}

/-- The image of a 2-morphism after an isomorphism. -/
theorem map₂_inv_comp {Z Y W : a ⟶ b} {E : Z ≅ Y} {M : π.obj a ⟶ π.obj b} {o : π.map Y ⟶ M}
    {k : π.map Z ⟶ M} {g : M ⟶ π.map W} (hE : π.map₂ E.hom ≫ o = k) {G : Z ⟶ W}
    (hG : π.map₂ G = k ≫ g) : π.map₂ (E.inv ≫ G) = o ≫ g := by
  have h : π.map₂ E.inv ≫ π.map₂ E.hom = 𝟙 _ := by
    rw [← π.map₂_comp, Iso.inv_hom_id, π.map₂_id]
  rw [π.map₂_comp, hG, ← hE, Category.assoc, reassoc_of% h]

/-- The image of a composite of factors that are compared with others. -/
theorem map₂_comp_comp_over {f f₁ : a ⟶ b} {g g₁ : b ⟶ c} {E₁ : f ⟶ f₁} {E₂ : g ⟶ g₁} {Y : a ⟶ c}
    {s : f₁ ≫ g₁ ⟶ Y} {M : π.obj a ⟶ π.obj b} {K : π.obj b ⟶ π.obj c} {L : π.obj a ⟶ π.obj c}
    {o₁ : π.map f₁ ≅ M} {o₂ : π.map g₁ ≅ K} {oY : π.map Y ⟶ L} {T : M ≫ K ⟶ L} {k₁ : π.map f ⟶ M}
    {k₂ : π.map g ⟶ K} (h₁ : π.map₂ E₁ ≫ o₁.hom = k₁) (h₂ : π.map₂ E₂ ≫ o₂.hom = k₂)
    (hs : π.map₂ s ≫ oY = (compOver o₁ o₂).hom ≫ T) :
    π.map₂ (E₁ ▷ g ≫ f₁ ◁ E₂ ≫ s) ≫ oY = (π.mapComp f g).hom ≫ k₁ ▷ _ ≫ M ◁ k₂ ≫ T := by
  subst h₁ h₂
  rw [π.map₂_comp, π.map₂_comp, Category.assoc, Category.assoc, hs,
    ← Category.assoc (π.map₂ (f₁ ◁ E₂)), map₂_whiskerLeft_compOver]
  simp only [π.map₂_whisker_right, Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]

/-- The same if only the first factor is compared. -/
theorem map₂_comp_over_right {f f₁ : a ⟶ b} {g : b ⟶ c} {E₁ : f ⟶ f₁} {Y : a ⟶ c}
    {s : f₁ ≫ g ⟶ Y} {M : π.obj a ⟶ π.obj b} {K : π.obj b ⟶ π.obj c} {L : π.obj a ⟶ π.obj c}
    {o₁ : π.map f₁ ≅ M} {o₂ : π.map g ≅ K} {oY : π.map Y ⟶ L} {T : M ≫ K ⟶ L} {k₁ : π.map f ⟶ M}
    (h₁ : π.map₂ E₁ ≫ o₁.hom = k₁) (hs : π.map₂ s ≫ oY = (compOver o₁ o₂).hom ≫ T) :
    π.map₂ (E₁ ▷ g ≫ s) ≫ oY = (π.mapComp f g).hom ≫ k₁ ▷ _ ≫ M ◁ o₂.hom ≫ T := by
  have := map₂_comp_comp_over (E₂ := 𝟙 g) (k₂ := o₂.hom) h₁
    (by rw [π.map₂_id, Category.id_comp]) hs
  simpa only [Bicategory.whiskerLeft_id, Category.id_comp] using this

/-- The image of a composite, from that of a part. -/
theorem map₂_comp_of_factor {X Y Z W : a ⟶ b} {p : X ⟶ Y} {q : Y ⟶ Z} {w : Z ⟶ W}
    {M : π.obj a ⟶ π.obj b} {o : π.map Z ⟶ M} {k : π.map X ⟶ M} {g : M ⟶ π.map W}
    (h : π.map₂ (p ≫ q) ≫ o = k) (hw : π.map₂ w = o ≫ g) : π.map₂ (p ≫ q ≫ w) = k ≫ g := by
  rw [← Category.assoc, π.map₂_comp, hw, reassoc_of% h]

/-- The comparison of a composite, after an isomorphism. -/
theorem compOver_comp_inv {f : a ⟶ b} {g : b ⟶ c} {M : π.obj a ⟶ π.obj b} {K : π.obj b ⟶ π.obj c}
    {L W : π.obj a ⟶ π.obj c} (i : π.map f ≅ M) (j : π.map g ≅ K) (T : M ≫ K ≅ L) (k : M ≫ K ⟶ W) :
    ((π.mapComp f g).hom ≫ i.hom ▷ _ ≫ M ◁ j.hom ≫ T.hom) ≫ T.inv ≫ k =
      (compOver i j).hom ≫ k := by
  simp [compOver_hom]

variable {r s : B} {x : r ⟶ s}

/-- A factorisation of a 2-morphism from a composite, through a generator on the left. -/
theorem whiskerRight_factor {X X₁ Z Y : r ⟶ r} {E : X ≅ X₁} {p : X₁ ⟶ Z} {s₀ : Y ≅ Z}
    {F₁ F₂ : r ⟶ s} {s₁ : X₁ ≫ x ≅ F₁} {s₂ : Z ≫ x ≅ F₂} {q : F₁ ⟶ F₂} {w : F₁ ⟶ x} {w' : F₂ ⟶ x}
    {G : X ≫ x ⟶ x} (hq : p ▷ x ≫ s₂.hom = s₁.hom ≫ q) (hw : q ≫ w' = w)
    (hG : w = (whiskerRightIso E x ≪≫ s₁).inv ≫ G) :
    (E.hom ≫ p ≫ s₀.inv) ▷ x ≫ s₀.hom ▷ x ≫ s₂.hom ≫ w' = G := by
  rw [← cancel_epi (whiskerRightIso E x ≪≫ s₁).inv, ← hG, ← hw]
  simp [reassoc_of% hq]

/-- A factorisation of a 2-morphism from a composite, through a generator on the right. -/
theorem whiskerLeft_factor {m m₁ : r ⟶ s} {σ σ₁ t : s ⟶ s} {E₁ : m ≅ m₁} {E₂ : σ ≅ σ₁} {p : σ₁ ⟶ t}
    {F₁ F₂ : r ⟶ s} {s₁ : m₁ ≫ σ₁ ≅ F₁} {s₂ : m₁ ≫ t ≅ F₂} {q : F₁ ⟶ F₂} {w : F₁ ⟶ x} {w' : F₂ ⟶ x}
    {G : m ≫ σ ⟶ x} (hq : m₁ ◁ p ≫ s₂.hom = s₁.hom ≫ q) (hw : q ≫ w' = w)
    (hG : w = (whiskerRightIso E₁ σ ≪≫ whiskerLeftIso m₁ E₂ ≪≫ s₁).inv ≫ G) :
    m ◁ (E₂.hom ≫ p) ≫ E₁.hom ▷ t ≫ s₂.hom ≫ w' = G := by
  rw [← cancel_epi (whiskerRightIso E₁ σ ≪≫ whiskerLeftIso m₁ E₂ ≪≫ s₁).inv, ← hG, ← hw]
  rw [whisker_exchange_assoc]
  simp [reassoc_of% hq]

/-- A universal arrow, compared with the composite. -/
theorem map₂_universal {X X₁ : r ⟶ r} {y : s ⟶ r} {Y : r ⟶ r} {E : X ≅ X₁} {b : X₁ ⟶ Y}
    {t : x ≫ y ≅ Y} {M L : π.obj r ⟶ π.obj r} {i : π.map X ≅ M} {T : M ≅ L} {o₁ : π.map X₁ ⟶ L}
    {oY : π.map Y ⟶ L} {c : π.map (x ≫ y) ≅ M} (hE : π.map₂ E.hom ≫ o₁ = (i ≪≫ T).hom)
    (hb : π.map₂ b ≫ oY = o₁) (ht : π.map₂ t.hom ≫ oY = c.hom ≫ T.hom) :
    π.map₂ (E.hom ≫ b ≫ t.inv) ≫ c.hom = i.hom := by
  have h : π.map₂ t.inv ≫ c.hom ≫ T.hom = oY := by
    rw [← ht, ← π.map₂_comp_assoc, Iso.inv_hom_id, π.map₂_id, Category.id_comp]
  rw [← cancel_mono T.hom, π.map₂_comp, π.map₂_comp]
  simp only [Category.assoc]
  rw [h, hb, hE, Iso.trans_hom]

/-- A 2-morphism to a composite, compared with the universal arrow. -/
theorem map₂_to_composite {X X₁ : r ⟶ r} {y y₁ : s ⟶ r} {Y : r ⟶ r} {E : X ≅ X₁} {b : X ⟶ x ≫ y}
    {E' : y ≅ y₁} {t : x ≫ y₁ ≅ Y} {H : π.obj s ⟶ π.obj r} {L : π.obj r ⟶ π.obj r}
    {i : π.map X ≅ π.map x ≫ H} {T : π.map x ≫ H ≅ L} {o₁ : π.map X₁ ⟶ L} {oY : π.map Y ⟶ L}
    {l' : π.map y ≅ H} {l₁ : π.map y₁ ≅ H} (hE : π.map₂ E.hom ≫ o₁ = (i ≪≫ T).hom)
    (hb : π.map₂ b ≫ (compOver (Iso.refl _) l').hom = i.hom) (hE' : π.map₂ E'.hom ≫ l₁.hom = l'.hom)
    (ht : π.map₂ t.hom ≫ oY = (compOver (Iso.refl _) l₁).hom ≫ T.hom) :
    π.map₂ (E.inv ≫ b ≫ x ◁ E'.hom ≫ t.hom) ≫ oY = o₁ := by
  have h₁ : π.map₂ (x ◁ E'.hom) ≫ (compOver (Iso.refl _) l₁).hom =
      (compOver (Iso.refl _) l').hom := by
    rw [map₂_whiskerLeft_compOver, hE', compOver_hom]
  have h₂ : π.map₂ E.inv ≫ i.hom ≫ T.hom = o₁ := by
    rw [← Iso.trans_hom, ← hE, ← π.map₂_comp_assoc, Iso.inv_hom_id, π.map₂_id, Category.id_comp]
  rw [π.map₂_comp, π.map₂_comp, π.map₂_comp]
  simp only [Category.assoc]
  rw [ht, reassoc_of% h₁, reassoc_of% hb, h₂]

/-- The factorisation through the universal arrow. -/
theorem universal_factor {X X₁ : r ⟶ r} {y₀ y y₁ : s ⟶ r} {Y₀ Y₁ : r ⟶ r} {E : X ≅ X₁}
    {b₀ : X₁ ⟶ Y₀} {t₀ : x ≫ y₀ ≅ Y₀} {t₁ : x ≫ y₁ ≅ Y₁} {b : X ⟶ x ≫ y} {E' : y ≅ y₁}
    {v : y₀ ⟶ y₁} {q : Y₀ ⟶ Y₁}
    (hq : x ◁ v ≫ t₁.hom = t₀.hom ≫ q) (hb : b₀ ≫ q = E.inv ≫ b ≫ x ◁ E'.hom ≫ t₁.hom) :
    (E.hom ≫ b₀ ≫ t₀.inv) ≫ x ◁ (v ≫ E'.inv) = b := by
  have h : t₀.inv ≫ x ◁ v = q ≫ t₁.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hq]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h, reassoc_of% hb]
  simp

/-- 2-morphisms that keep the universal arrow. -/
theorem universal_keep {X X₁ : r ⟶ r} {y₀ : s ⟶ r} {Y₀ : r ⟶ r} {E : X ≅ X₁} {b₀ : X₁ ⟶ Y₀}
    {t₀ : x ≫ y₀ ≅ Y₀} {v : y₀ ⟶ y₀} {q : Y₀ ⟶ Y₀} (hq : x ◁ v ≫ t₀.hom = t₀.hom ≫ q)
    (h : (E.hom ≫ b₀ ≫ t₀.inv) ≫ x ◁ v = E.hom ≫ b₀ ≫ t₀.inv) : b₀ ≫ q = b₀ := by
  have h₁ : t₀.inv ≫ x ◁ v = q ≫ t₀.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hq]
  simp only [Category.assoc] at h
  rw [h₁, cancel_epi, ← Category.assoc, cancel_mono] at h
  exact h

variable {r s : B} {x : r ⟶ s} {H : π.obj s ⟶ π.obj r} (adj : π.map x ⊣ H)

/-- The counit, after composition with an arrow that is compared with the composite. -/
theorem whiskerRight_comp_counit {X : r ⟶ r} {L : π.obj r ⟶ π.obj r} {L₂ : π.obj r ⟶ π.obj s}
    (T : π.map x ≫ H ≅ L) (T₂ : L ≫ π.map x ≅ L₂) (k : π.map X ≅ π.map x ≫ H) :
    ((π.mapComp X x).hom ≫ (k.hom ≫ T.hom) ▷ _ ≫ L ◁ 𝟙 _ ≫ T₂.hom) ≫
        T₂.inv ≫ T.inv ▷ _ ≫ counitAfter adj =
      (compOver k (Iso.refl _)).hom ≫ counitAfter adj := by
  simp [compOver_hom]

/-- The image of a 2-morphism through a generator. -/
theorem map₂_through_generator {Y Z : r ⟶ r} {F : r ⟶ s} {L : π.obj r ⟶ π.obj r}
    {L₂ : π.obj r ⟶ π.obj s} {T : π.map x ≫ H ≅ L} {T₂ : L ≫ π.map x ≅ L₂} {s₀ : Y ≅ Z}
    {t : Z ≫ x ≅ F} {w : F ⟶ x} {c : π.map Y ≅ π.map x ≫ H} {o : π.map Z ≅ L} {oF : π.map F ⟶ L₂}
    {g : L₂ ⟶ π.map x} (h₀ : π.map₂ s₀.hom ≫ o.hom = c.hom ≫ T.hom)
    (ht : π.map₂ t.hom ≫ oF = (compOver o (Iso.refl _)).hom ≫ T₂.hom) (hw : π.map₂ w = oF ≫ g)
    (hg : g = T₂.inv ≫ T.inv ▷ _ ≫ counitAfter adj) :
    π.map₂ (s₀.hom ▷ x ≫ t.hom ≫ w) = (compOver c (Iso.refl _)).hom ≫ counitAfter adj := by
  rw [map₂_comp_of_factor (map₂_comp_over_right h₀ ht) hw, hg]
  exact whiskerRight_comp_counit adj T T₂ c

end Supplements

end
