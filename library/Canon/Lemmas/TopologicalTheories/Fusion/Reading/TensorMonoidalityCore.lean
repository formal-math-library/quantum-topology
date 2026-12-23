/-
The monoidality cell of a composite half-braiding from readings of its pieces.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.AssociatorCellCore
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.BraidPasting
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Composites

/-!
# The monoidality cell of a composite half-braiding from readings

The monoidality cell of a composite half-braiding is pasted from ten cells. When the associators
read as identities and the monoidality cells of the factors read as unitors along isomorphisms with
composites, the cell reads as the unitors along the interchange of the two middle factors.

* `FarTopology.Fusion.mergeIso`: the interchange of the middle factors.
* `FarTopology.Fusion.core_tensorMonoidality`: the statement over plain cells.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {Q : Type u} [Bicategory.{w, v} Q]

variable {o₀ o₁ o₂ o₅ o₃ o₄ : Q} {e₁ : o₀ ⟶ o₁} {e₂ : o₁ ⟶ o₂} {e₃ : o₂ ⟶ o₃} {e₄ : o₃ ⟶ o₄}
  {f₂ : o₁ ⟶ o₅} {f₃ : o₅ ⟶ o₃}

/-- The two middle factors of four change their order. -/
def mergeIso {E : o₂ ⟶ o₄} (N : f₂ ≫ f₃ ≅ e₂ ≫ e₃) (ν : E ≅ e₃ ≫ e₄) :
    (e₁ ≫ f₂) ≫ f₃ ≫ e₄ ≅ (e₁ ≫ e₂) ≫ E :=
  α_ _ _ _ ≪≫ whiskerLeftIso e₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso N e₄ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerLeftIso _ ν.symm

/-- The inverse of the interchange of the middle factors, between identities. -/
abbrev interchangeCell (N : f₂ ≫ f₃ ≅ e₂ ≫ e₃) :
    e₂ ≫ 𝟙 o₂ ≫ 𝟙 o₂ ≫ 𝟙 o₂ ≫ e₃ ⟶ 𝟙 o₁ ≫ f₂ ≫ f₃ ≫ 𝟙 o₃ :=
  𝟙 (e₂ ≫ 𝟙 o₂ ≫ 𝟙 o₂ ≫ 𝟙 o₂ ≫ e₃) ⊗≫ N.inv ⊗≫ 𝟙 (𝟙 o₁ ≫ f₂ ≫ f₃ ≫ 𝟙 o₃)

/-- The coherence between two factors with identities inside and with identities around. -/
abbrev gatherCell {a b c : Q} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ 𝟙 b ≫ 𝟙 b ≫ g ⟶ 𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c :=
  𝟙 (f ≫ 𝟙 b ≫ 𝟙 b ≫ g) ⊗≫ 𝟙 (𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c)

/-- Right unitors read as right unitors. -/
theorem Reads.rightUnitor {a b : Q} {f f' : a ⟶ b} {ef : f ≅ f'} :
    Reads (ρ_ f).hom (readComp ef (Iso.refl (𝟙 b))) ef (ρ_ f').hom := by
  simp [Reads, readComp]

/-- Inverse right unitors read as inverse right unitors. -/
theorem Reads.rightUnitor_inv {a b : Q} {f f' : a ⟶ b} {ef : f ≅ f'} :
    Reads (ρ_ f).inv ef (readComp ef (Iso.refl (𝟙 b))) (ρ_ f').inv :=
  Reads.inv Reads.rightUnitor

/-- **The interchange past a pentagonator from readings.** -/
theorem core_interchangePast {R₄ Q₀ : o₁ ⟶ o₂} {R₅ A L₁ B₁ B₂ : o₂ ⟶ o₂} {L₂ P₀ : o₂ ⟶ o₃}
    {A' : o₁ ⟶ o₁} {P₁ : o₁ ⟶ o₅} {Q₁ : o₅ ⟶ o₃} {A'' : o₃ ⟶ o₃} {r₄ : R₄ ≅ e₂} {q₀ : Q₀ ≅ e₂}
    {r₅ : R₅ ≅ 𝟙 o₂} {ra : A ≅ 𝟙 o₂} {l₁ : L₁ ≅ 𝟙 o₂} {b₁ : B₁ ≅ 𝟙 o₂} {b₂ : B₂ ≅ 𝟙 o₂}
    {l₂ : L₂ ≅ e₃} {p₀ : P₀ ≅ e₃} {a' : A' ≅ 𝟙 o₁} {p₁ : P₁ ≅ f₂} {q₁ : Q₁ ≅ f₃}
    {a'' : A'' ≅ 𝟙 o₃} (N : f₂ ≫ f₃ ≅ e₂ ≫ e₃) (π : R₅ ≫ A ≫ L₁ ≅ B₁ ≫ B₂)
    (n₁ : R₄ ≫ B₁ ≅ A' ≫ Q₀) (n₂ : B₂ ≫ L₂ ≅ P₀ ≫ A'') (i : Q₀ ≫ P₀ ≅ P₁ ≫ Q₁)
    (hπ : Reads π.hom (readComp r₅ (readComp ra l₁)) (readComp b₁ b₂)
      (𝟙 (𝟙 o₂ ≫ 𝟙 o₂ ≫ 𝟙 o₂) ⊗≫ 𝟙 (𝟙 o₂ ≫ 𝟙 o₂)))
    (hn₁ : Reads n₁.hom (readComp r₄ b₁) (readComp a' q₀) ((ρ_ e₂).hom ≫ (λ_ e₂).inv))
    (hn₂ : Reads n₂.hom (readComp b₂ l₂) (readComp p₀ a'') ((λ_ e₃).hom ≫ (ρ_ e₃).inv))
    (hi : Reads i.hom (readComp q₀ p₀) (readComp p₁ q₁) N.inv) :
    Reads (Iso.refl _ ≪⊗≫ whiskerLeftIso R₄ (whiskerRightIso π L₂) ≪⊗≫
        whiskerRightIso n₁ (B₂ ≫ L₂) ≪⊗≫ whiskerLeftIso (A' ≫ Q₀) n₂ ≪⊗≫
        whiskerLeftIso A' (whiskerRightIso i A'') ≪⊗≫ Iso.refl _ :
          R₄ ≫ R₅ ≫ A ≫ L₁ ≫ L₂ ≅ A' ≫ P₁ ≫ Q₁ ≫ A'').hom
      (readComp r₄ (readComp r₅ (readComp ra (readComp l₁ l₂))))
      (readComp a' (readComp p₁ (readComp q₁ a'')))
      (interchangeCell N) := by
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
    Category.comp_id, id_whiskerRight]
  apply Reads.of_eq (e := rfl)
  · repeat' first
      | assumption
      | exact Reads.associator
      | exact Reads.associator_inv
      | exact Reads.id
      | exact Reads.leftUnitor
      | exact Reads.rightUnitor
      | exact Reads.leftUnitor_inv
      | exact Reads.rightUnitor_inv
      | apply Reads.whiskerLeft
      | apply Reads.whiskerRight
      | apply Reads.comp
  bicategory

/-- **The two passings of the right factor brought together, from readings.** -/
theorem core_gatherRight {R₂ : o₀ ⟶ o₁} {R₃ A' A₁ L Bi : o₁ ⟶ o₁} {P₁ U : o₁ ⟶ o₅}
    {A₀ : o₀ ⟶ o₀} {V : o₀ ⟶ o₁} {Ai : o₅ ⟶ o₅} {r₂ : R₂ ≅ e₁} {r₃ : R₃ ≅ 𝟙 o₁}
    {a' : A' ≅ 𝟙 o₁} {a₁ : A₁ ≅ 𝟙 o₁} {l : L ≅ 𝟙 o₁} {bi : Bi ≅ 𝟙 o₁} {p₁ : P₁ ≅ f₂}
    {u : U ≅ f₂} {a₀ : A₀ ≅ 𝟙 o₀} {v : V ≅ e₁} {ai : Ai ≅ 𝟙 o₅}
    (q : R₃ ≫ A' ≅ A₁ ≫ L ≫ Bi) (n : Bi ≫ P₁ ≅ U ≫ Ai) (n' : R₂ ≫ A₁ ≅ A₀ ≫ V)
    (hq : Reads q.hom (readComp r₃ a') (readComp a₁ (readComp l bi))
      (𝟙 (𝟙 o₁ ≫ 𝟙 o₁) ⊗≫ 𝟙 (𝟙 o₁ ≫ 𝟙 o₁ ≫ 𝟙 o₁)))
    (hn : Reads n.hom (readComp bi p₁) (readComp u ai) ((λ_ f₂).hom ≫ (ρ_ f₂).inv))
    (hn' : Reads n'.hom (readComp r₂ a₁) (readComp a₀ v) ((ρ_ e₁).hom ≫ (λ_ e₁).inv)) :
    Reads (Iso.refl _ ≪⊗≫ whiskerLeftIso R₂ (whiskerRightIso q P₁) ≪⊗≫
        whiskerLeftIso (R₂ ≫ A₁ ≫ L) n ≪⊗≫ whiskerRightIso n' (L ≫ U ≫ Ai) ≪⊗≫ Iso.refl _ :
          R₂ ≫ R₃ ≫ A' ≫ P₁ ≅ A₀ ≫ V ≫ L ≫ U ≫ Ai).hom
      (readComp r₂ (readComp r₃ (readComp a' p₁)))
      (readComp a₀ (readComp v (readComp l (readComp u ai))))
      (gatherCell e₁ f₂) := by
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
    Category.comp_id, id_whiskerRight]
  apply Reads.of_eq (e := rfl)
  · repeat' first
      | assumption
      | exact Reads.associator
      | exact Reads.associator_inv
      | exact Reads.id
      | exact Reads.leftUnitor
      | exact Reads.rightUnitor
      | exact Reads.leftUnitor_inv
      | exact Reads.rightUnitor_inv
      | apply Reads.whiskerLeft
      | apply Reads.whiskerRight
      | apply Reads.comp
  bicategory

/-- **The two passings of the left factor brought together, from readings.** -/
theorem core_gatherLeft {Q₁ : o₅ ⟶ o₃} {A'' L₃ Bi C D : o₃ ⟶ o₃} {L₄ U : o₃ ⟶ o₄}
    {A₅ : o₄ ⟶ o₄} {Ai : o₅ ⟶ o₅} {V : o₅ ⟶ o₃} {q₁ : Q₁ ≅ f₃} {a'' : A'' ≅ 𝟙 o₃}
    {l₃ : L₃ ≅ 𝟙 o₃} {bi : Bi ≅ 𝟙 o₃} {c : C ≅ 𝟙 o₃} {d : D ≅ 𝟙 o₃} {l₄ : L₄ ≅ e₄}
    {u : U ≅ e₄} {a₅ : A₅ ≅ 𝟙 o₄} {ai : Ai ≅ 𝟙 o₅} {v : V ≅ f₃}
    (q : A'' ≫ L₃ ≅ Bi ≫ C ≫ D) (n : D ≫ L₄ ≅ U ≫ A₅) (n' : Q₁ ≫ Bi ≅ Ai ≫ V)
    (hq : Reads q.hom (readComp a'' l₃) (readComp bi (readComp c d))
      (𝟙 (𝟙 o₃ ≫ 𝟙 o₃) ⊗≫ 𝟙 (𝟙 o₃ ≫ 𝟙 o₃ ≫ 𝟙 o₃)))
    (hn : Reads n.hom (readComp d l₄) (readComp u a₅) ((λ_ e₄).hom ≫ (ρ_ e₄).inv))
    (hn' : Reads n'.hom (readComp q₁ bi) (readComp ai v) ((ρ_ f₃).hom ≫ (λ_ f₃).inv)) :
    Reads (Iso.refl _ ≪⊗≫ whiskerLeftIso Q₁ (whiskerRightIso q L₄) ≪⊗≫
        whiskerLeftIso (Q₁ ≫ Bi ≫ C) n ≪⊗≫ whiskerRightIso n' (C ≫ U ≫ A₅) ≪⊗≫ Iso.refl _ :
          Q₁ ≫ A'' ≫ L₃ ≫ L₄ ≅ Ai ≫ V ≫ C ≫ U ≫ A₅).hom
      (readComp q₁ (readComp a'' (readComp l₃ l₄)))
      (readComp ai (readComp v (readComp c (readComp u a₅))))
      (gatherCell f₃ e₄) := by
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
    Category.comp_id, id_whiskerRight]
  apply Reads.of_eq (e := rfl)
  · repeat' first
      | assumption
      | exact Reads.associator
      | exact Reads.associator_inv
      | exact Reads.id
      | exact Reads.leftUnitor
      | exact Reads.rightUnitor
      | exact Reads.leftUnitor_inv
      | exact Reads.rightUnitor_inv
      | apply Reads.whiskerLeft
      | apply Reads.whiskerRight
      | apply Reads.comp
  bicategory

/-- **The associators between the two passings, from readings.** -/
theorem core_middleAssociators {o : Q} {L A₁ A₂ D₁ D₂ A₀ A₃ : o ⟶ o} {l : L ≅ 𝟙 o}
    {a₁ : A₁ ≅ 𝟙 o} {a₂ : A₂ ≅ 𝟙 o} {d₁ : D₁ ≅ 𝟙 o} {d₂ : D₂ ≅ 𝟙 o} {a₀ : A₀ ≅ 𝟙 o}
    {a₃ : A₃ ≅ 𝟙 o} (c : 𝟙 o ≅ D₁ ≫ A₀) (q : A₀ ≫ L ≫ A₁ ≅ D₂ ≫ A₃) (u : A₃ ≫ A₂ ≅ 𝟙 o)
    (hc : Reads c.hom (Iso.refl _) (readComp d₁ a₀) (λ_ (𝟙 o)).inv)
    (hq : Reads q.hom (readComp a₀ (readComp l a₁)) (readComp d₂ a₃)
      (𝟙 (𝟙 o ≫ 𝟙 o ≫ 𝟙 o) ⊗≫ 𝟙 (𝟙 o ≫ 𝟙 o)))
    (hu : Reads u.hom (readComp a₃ a₂) (Iso.refl _) (λ_ (𝟙 o)).hom) :
    Reads (Iso.refl _ ≪⊗≫ whiskerRightIso c (L ≫ A₁ ≫ A₂) ≪⊗≫
        whiskerLeftIso D₁ (whiskerRightIso q A₂) ≪⊗≫ whiskerLeftIso (D₁ ≫ D₂) u ≪⊗≫
          Iso.refl _ : L ≫ A₁ ≫ A₂ ≅ D₁ ≫ D₂).hom
      (readComp l (readComp a₁ a₂)) (readComp d₁ d₂)
      (𝟙 (𝟙 o ≫ 𝟙 o ≫ 𝟙 o) ⊗≫ 𝟙 (𝟙 o ≫ 𝟙 o)) := by
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
    Category.comp_id, id_whiskerRight]
  apply Reads.of_eq (e := rfl)
  · repeat' first
      | assumption
      | exact Reads.associator
      | exact Reads.associator_inv
      | exact Reads.id
      | exact Reads.leftUnitor
      | exact Reads.rightUnitor
      | exact Reads.leftUnitor_inv
      | exact Reads.rightUnitor_inv
      | apply Reads.whiskerLeft
      | apply Reads.whiskerRight
      | apply Reads.comp
  bicategory

/-- **The monoidality cell of a composite half-braiding from readings.** -/
theorem core_tensorMonoidality {F : o₀ ⟶ o₂} {G : o₂ ⟶ o₄} {R₁ A₀ Y₁ B₁ B₂ : o₀ ⟶ o₀}
    {R₂ V₁ : o₀ ⟶ o₁} {R₃ L₀ A' : o₁ ⟶ o₁} {R₄ : o₁ ⟶ o₂} {R₅ A L₁ : o₂ ⟶ o₂}
    {L₂ : o₂ ⟶ o₃} {L₃ A'' C : o₃ ⟶ o₃} {L₄ U' : o₃ ⟶ o₄} {L₅ A₅ J N₁ N₂ : o₄ ⟶ o₄}
    {P₁ U : o₁ ⟶ o₅} {K : o₀ ⟶ o₅} {M₁ Ai Ai₀ D₁ D₂ Y₂ : o₅ ⟶ o₅} {Q₁ V : o₅ ⟶ o₃}
    {H : o₅ ⟶ o₄} {E : o₂ ⟶ o₄} {eF : F ≅ e₁ ≫ e₂} {eG : G ≅ E} {r₁ : R₁ ≅ 𝟙 o₀}
    {r₂ : R₂ ≅ e₁} {r₃ : R₃ ≅ 𝟙 o₁} {r₄ : R₄ ≅ e₂} {r₅ : R₅ ≅ 𝟙 o₂} {ra : A ≅ 𝟙 o₂}
    {l₁ : L₁ ≅ 𝟙 o₂} {l₂ : L₂ ≅ e₃} {l₃ : L₃ ≅ 𝟙 o₃} {l₄ : L₄ ≅ e₄} {l₅ : L₅ ≅ 𝟙 o₄}
    {a' : A' ≅ 𝟙 o₁} {p₁ : P₁ ≅ f₂} {q₁ : Q₁ ≅ f₃} {a'' : A'' ≅ 𝟙 o₃} {a₀ : A₀ ≅ 𝟙 o₀}
    {v₁ : V₁ ≅ e₁} {l₀ : L₀ ≅ 𝟙 o₁} {u : U ≅ f₂} {ai : Ai ≅ 𝟙 o₅} {y₁ : Y₁ ≅ 𝟙 o₀}
    {eK : K ≅ e₁ ≫ f₂} {m₁ : M₁ ≅ 𝟙 o₅} {b₁ : B₁ ≅ 𝟙 o₀} {b₂ : B₂ ≅ 𝟙 o₀}
    {ai₀ : Ai₀ ≅ 𝟙 o₅} {v : V ≅ f₃} {c : C ≅ 𝟙 o₃} {u' : U' ≅ e₄} {a₅ : A₅ ≅ 𝟙 o₄}
    {d₁ : D₁ ≅ 𝟙 o₅} {d₂ : D₂ ≅ 𝟙 o₅} {y₂ : Y₂ ≅ 𝟙 o₅} {eH : H ≅ f₃ ≫ e₄} {j : J ≅ 𝟙 o₄}
    {n₁ : N₁ ≅ 𝟙 o₄} {n₂ : N₂ ≅ 𝟙 o₄} (N : f₂ ≫ f₃ ≅ e₂ ≫ e₃) (ν : E ≅ e₃ ≫ e₄)
    (μR : F ≅ R₁ ≫ R₂ ≫ R₃ ≫ R₄ ≫ R₅) (μL : G ≅ L₁ ≫ L₂ ≫ L₃ ≫ L₄ ≫ L₅)
    (cI : R₄ ≫ R₅ ≫ A ≫ L₁ ≫ L₂ ≅ A' ≫ P₁ ≫ Q₁ ≫ A'')
    (cR : R₂ ≫ R₃ ≫ A' ≫ P₁ ≅ A₀ ≫ V₁ ≫ L₀ ≫ U ≫ Ai)
    (cK : V₁ ≫ L₀ ≫ U ≅ Y₁ ≫ K ≫ M₁) (π₁ : R₁ ≫ A₀ ≫ Y₁ ≅ B₁ ≫ B₂)
    (cL : Q₁ ≫ A'' ≫ L₃ ≫ L₄ ≅ Ai₀ ≫ V ≫ C ≫ U' ≫ A₅) (cM : M₁ ≫ Ai ≫ Ai₀ ≅ D₁ ≫ D₂)
    (cH : V ≫ C ≫ U' ≅ Y₂ ≫ H ≫ J) (w : D₂ ≫ Y₂ ≅ 𝟙 o₅) (π₂ : J ≫ A₅ ≫ L₅ ≅ N₁ ≫ N₂)
    (hμR : Reads μR.hom eF (readComp r₁ (readComp r₂ (readComp r₃ (readComp r₄ r₅))))
      (𝟙 (e₁ ≫ e₂) ⊗≫ 𝟙 (𝟙 o₀ ≫ e₁ ≫ 𝟙 o₁ ≫ e₂ ≫ 𝟙 o₂)))
    (hμL : Reads μL.hom eG (readComp l₁ (readComp l₂ (readComp l₃ (readComp l₄ l₅))))
      (𝟙 E ⊗≫ ν.hom ⊗≫ 𝟙 (𝟙 o₂ ≫ e₃ ≫ 𝟙 o₃ ≫ e₄ ≫ 𝟙 o₄)))
    (hI : Reads cI.hom (readComp r₄ (readComp r₅ (readComp ra (readComp l₁ l₂))))
      (readComp a' (readComp p₁ (readComp q₁ a'')))
      (interchangeCell N))
    (hR : Reads cR.hom (readComp r₂ (readComp r₃ (readComp a' p₁)))
      (readComp a₀ (readComp v₁ (readComp l₀ (readComp u ai))))
      (gatherCell e₁ f₂))
    (hK : Reads cK.hom (readComp v₁ (readComp l₀ u)) (readComp y₁ (readComp eK m₁))
      (passTensorCellIso e₁ f₂).inv)
    (hπ₁ : Reads π₁.hom (readComp r₁ (readComp a₀ y₁)) (readComp b₁ b₂)
      (𝟙 (𝟙 o₀ ≫ 𝟙 o₀ ≫ 𝟙 o₀) ⊗≫ 𝟙 (𝟙 o₀ ≫ 𝟙 o₀)))
    (hL : Reads cL.hom (readComp q₁ (readComp a'' (readComp l₃ l₄)))
      (readComp ai₀ (readComp v (readComp c (readComp u' a₅))))
      (gatherCell f₃ e₄))
    (hM : Reads cM.hom (readComp m₁ (readComp ai ai₀)) (readComp d₁ d₂)
      (𝟙 (𝟙 o₅ ≫ 𝟙 o₅ ≫ 𝟙 o₅) ⊗≫ 𝟙 (𝟙 o₅ ≫ 𝟙 o₅)))
    (hH : Reads cH.hom (readComp v (readComp c u')) (readComp y₂ (readComp eH j))
      (passTensorCellIso f₃ e₄).inv)
    (hw : Reads w.hom (readComp d₂ y₂) (Iso.refl _) (λ_ (𝟙 o₅)).hom)
    (hπ₂ : Reads π₂.hom (readComp j (readComp a₅ l₅)) (readComp n₁ n₂)
      (𝟙 (𝟙 o₄ ≫ 𝟙 o₄ ≫ 𝟙 o₄) ⊗≫ 𝟙 (𝟙 o₄ ≫ 𝟙 o₄))) :
    Reads (whiskerRightIso μR (A ≫ G) ≪≫
        whiskerLeftIso (R₁ ≫ R₂ ≫ R₃ ≫ R₄ ≫ R₅) (whiskerLeftIso A μL) ≪⊗≫
        whiskerLeftIso (R₁ ≫ R₂ ≫ R₃) (whiskerRightIso cI (L₃ ≫ L₄ ≫ L₅)) ≪⊗≫
        whiskerLeftIso R₁ (whiskerRightIso cR (Q₁ ≫ A'' ≫ L₃ ≫ L₄ ≫ L₅)) ≪⊗≫
        whiskerLeftIso (R₁ ≫ A₀)
          (whiskerRightIso cK (Ai ≫ Q₁ ≫ A'' ≫ L₃ ≫ L₄ ≫ L₅)) ≪⊗≫
        whiskerRightIso π₁ (K ≫ M₁ ≫ Ai ≫ Q₁ ≫ A'' ≫ L₃ ≫ L₄ ≫ L₅) ≪⊗≫
        whiskerLeftIso (B₁ ≫ B₂ ≫ K ≫ M₁ ≫ Ai) (whiskerRightIso cL L₅) ≪⊗≫
        whiskerLeftIso (B₁ ≫ B₂ ≫ K) (whiskerRightIso cM (V ≫ C ≫ U' ≫ A₅ ≫ L₅)) ≪⊗≫
        whiskerLeftIso (B₁ ≫ B₂ ≫ K ≫ D₁ ≫ D₂) (whiskerRightIso cH (A₅ ≫ L₅)) ≪⊗≫
        whiskerLeftIso (B₁ ≫ B₂ ≫ K ≫ D₁) (whiskerRightIso w (H ≫ J ≫ A₅ ≫ L₅)) ≪⊗≫
        whiskerLeftIso (B₁ ≫ B₂ ≫ K ≫ D₁ ≫ H) π₂ ≪⊗≫ Iso.refl _ :
          F ≫ A ≫ G ≅ B₁ ≫ (B₂ ≫ K ≫ D₁ ≫ H ≫ N₁) ≫ N₂).hom
      (readComp eF (readComp ra eG))
      (readComp b₁ (readComp (readComp b₂ (readComp eK (readComp d₁ (readComp eH n₁))) ≪≫
        readDrop (e₁ ≫ f₂) (f₃ ≫ e₄) ≪≫ mergeIso N ν) n₂))
      (passTensorCellIso (e₁ ≫ e₂) E).inv := by
  have h : Reads (whiskerRightIso μR (A ≫ G) ≪≫
        whiskerLeftIso (R₁ ≫ R₂ ≫ R₃ ≫ R₄ ≫ R₅) (whiskerLeftIso A μL) ≪⊗≫
        whiskerLeftIso (R₁ ≫ R₂ ≫ R₃) (whiskerRightIso cI (L₃ ≫ L₄ ≫ L₅)) ≪⊗≫
        whiskerLeftIso R₁ (whiskerRightIso cR (Q₁ ≫ A'' ≫ L₃ ≫ L₄ ≫ L₅)) ≪⊗≫
        whiskerLeftIso (R₁ ≫ A₀)
          (whiskerRightIso cK (Ai ≫ Q₁ ≫ A'' ≫ L₃ ≫ L₄ ≫ L₅)) ≪⊗≫
        whiskerRightIso π₁ (K ≫ M₁ ≫ Ai ≫ Q₁ ≫ A'' ≫ L₃ ≫ L₄ ≫ L₅) ≪⊗≫
        whiskerLeftIso (B₁ ≫ B₂ ≫ K ≫ M₁ ≫ Ai) (whiskerRightIso cL L₅) ≪⊗≫
        whiskerLeftIso (B₁ ≫ B₂ ≫ K) (whiskerRightIso cM (V ≫ C ≫ U' ≫ A₅ ≫ L₅)) ≪⊗≫
        whiskerLeftIso (B₁ ≫ B₂ ≫ K ≫ D₁ ≫ D₂) (whiskerRightIso cH (A₅ ≫ L₅)) ≪⊗≫
        whiskerLeftIso (B₁ ≫ B₂ ≫ K ≫ D₁) (whiskerRightIso w (H ≫ J ≫ A₅ ≫ L₅)) ≪⊗≫
        whiskerLeftIso (B₁ ≫ B₂ ≫ K ≫ D₁ ≫ H) π₂ ≪⊗≫ Iso.refl _ :
          F ≫ A ≫ G ≅ B₁ ≫ (B₂ ≫ K ≫ D₁ ≫ H ≫ N₁) ≫ N₂).hom
      (readComp eF (readComp ra eG))
      (readComp b₁ (readComp (readComp b₂ (readComp eK (readComp d₁ (readComp eH n₁)))) n₂))
      (𝟙 ((e₁ ≫ e₂) ≫ 𝟙 o₂ ≫ E) ⊗≫ (e₁ ≫ e₂) ◁ ν.hom ⊗≫ e₁ ◁ N.inv ▷ e₄ ⊗≫
        𝟙 (𝟙 o₀ ≫ (𝟙 o₀ ≫ (e₁ ≫ f₂) ≫ 𝟙 o₅ ≫ (f₃ ≫ e₄) ≫ 𝟙 o₄) ≫ 𝟙 o₄)) := by
    simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
      Category.comp_id, id_whiskerRight]
    apply Reads.of_eq (e := rfl)
    · repeat' first
        | assumption
        | exact Reads.associator
        | exact Reads.associator_inv
        | exact Reads.id
        | exact Reads.leftUnitor
        | exact Reads.rightUnitor
        | exact Reads.leftUnitor_inv
        | exact Reads.rightUnitor_inv
        | apply Reads.whiskerLeft
        | apply Reads.whiskerRight
        | apply Reads.comp
    simp only [passTensorCellIso, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
    bicategory
  unfold Reads at h ⊢
  refine (congrArg (_ ≫ ·) ?_).trans ((reassoc_of% h)
    ((readComp (Iso.refl (𝟙 o₀)) (readComp (readDrop (e₁ ≫ f₂) (f₃ ≫ e₄) ≪≫ mergeIso N ν)
      (Iso.refl (𝟙 o₄)))).hom) |>.trans (congrArg (_ ≫ ·) ?_))
  · simp only [← Iso.trans_hom, ← readComp_trans, Iso.trans_refl]
  · simp only [passTensorCellIso, mergeIso, readComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv,
      Iso.symm_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
      id_whiskerRight, Category.id_comp]
    calc
      _ = 𝟙 _ ⊗≫ (e₁ ≫ e₂) ◁ ν.hom ⊗≫ e₁ ◁ (N.inv ≫ N.hom) ▷ e₄ ⊗≫ (e₁ ≫ e₂) ◁ ν.inv ⊗≫
            𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (e₁ ≫ e₂) ◁ (ν.hom ≫ ν.inv) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory

section Glue

variable {p q r : Q}

/-- A read naturality followed by a change of the last factor. -/
theorem core_natStep {W E : p ⟶ q} {Aq : q ⟶ q} {Ap : p ⟶ p} {V V' : p ⟶ q} {eA : Aq ≅ 𝟙 q}
    {eA₀ : Ap ≅ 𝟙 p} {e : W ≅ E} {e' : V' ≅ E} {T : V ≅ V'} {N : W ≫ Aq ≅ Ap ≫ V}
    (h : Reads N.hom (readComp e eA) (readComp eA₀ (T ≪≫ e')) ((ρ_ E).hom ≫ (λ_ E).inv)) :
    Reads (N ≪≫ whiskerLeftIso Ap T).hom (readComp e eA) (readComp eA₀ e')
      ((ρ_ E).hom ≫ (λ_ E).inv) := by
  unfold Reads at *
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Bicategory.whiskerLeft_comp, Category.assoc] at h ⊢
  rw [← h, whisker_exchange_assoc]

/-- A change of the first factor followed by a read naturality. -/
theorem core_natStepLeft {W W' E : p ⟶ q} {Aq : q ⟶ q} {Ap : p ⟶ p} {V : p ⟶ q}
    {eA : Aq ≅ 𝟙 q} {eA₀ : Ap ≅ 𝟙 p} {e : W' ≅ E} {e' : V ≅ E} {T : W ≅ W'} {T₀ : W' ≅ W}
    (hT : T₀.hom = T.inv) {N : W ≫ Aq ≅ Ap ≫ V}
    (h : Reads N.hom (readComp (T ≪≫ e) eA) (readComp eA₀ e') ((ρ_ E).hom ≫ (λ_ E).inv)) :
    Reads (whiskerRightIso T₀ Aq ≪≫ N).hom (readComp e eA) (readComp eA₀ e')
      ((ρ_ E).hom ≫ (λ_ E).inv) := by
  unfold Reads at *
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, Category.assoc] at h ⊢
  rw [h, hT, inv_hom_whiskerRight_assoc]

/-- An inverse of a trivialised 2-morphism out of an identity reads as a unitor. -/
theorem core_reads_cancel {o : Q} {f g : o ⟶ o} {η : 𝟙 o ≅ f ≫ g} {a : f ≅ 𝟙 o} {b : g ≅ 𝟙 o}
    (h : HigherFusion.IsTriv η.hom (Iso.refl (𝟙 o))
      (HigherFusion.trivComp a b)) :
    Reads η.symm.hom (readComp a b) (Iso.refl (𝟙 o)) (λ_ (𝟙 o)).hom := by
  unfold HigherFusion.IsTriv at h
  unfold Reads
  have e : η.inv = (HigherFusion.trivComp a b).hom :=
    (Iso.inv_comp_eq η).2 (h.trans (Iso.refl_hom _)).symm |> fun z => by simpa using z
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, e]
  simp [readComp, unitors_equal]

/-- A reading preceded by an isomorphism of the source. -/
theorem core_reads_pre {f g f' f'' g' : p ⟶ q} {η : f ⟶ g} {ef : f ≅ f'} {eg : g ≅ g'}
    {η' : f' ⟶ g'} (h : Reads η ef eg η') (d : f' ≅ f'') :
    Reads η (ef ≪≫ d) eg (d.inv ≫ η') := by
  unfold Reads at *
  simp [h]

/-- Readings of the two passings, read further. -/
theorem core_readDropFurther {a b c : Q} {A₁ : a ⟶ a} {K : a ⟶ b} {A₂ : b ⟶ b} {H : b ⟶ c}
    {A₃ : c ⟶ c} {K₁ K₀ : a ⟶ b} {H₁ H₀ : b ⟶ c} (a₁ : A₁ ≅ 𝟙 a) (eK : K ≅ K₁) (a₂ : A₂ ≅ 𝟙 b)
    (eH : H ≅ H₁) (a₃ : A₃ ≅ 𝟙 c) (k : K₁ ≅ K₀) (h : H₁ ≅ H₀) :
    (readComp a₁ (readComp eK (readComp a₂ (readComp eH a₃))) ≪≫ readDrop K₁ H₁) ≪≫
        readComp k h =
      readComp a₁ (readComp (eK ≪≫ k) (readComp a₂ (readComp (eH ≪≫ h) a₃))) ≪≫
        readDrop K₀ H₀ := by
  have e : readDrop K₁ H₁ ≪≫ readComp k h =
      readComp (Iso.refl (𝟙 a)) (readComp k (readComp (Iso.refl (𝟙 b))
        (readComp h (Iso.refl (𝟙 c))))) ≪≫ readDrop K₀ H₀ := by
    ext
    simp only [readComp, readDrop, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Iso.refl_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    calc
      _ = 𝟙 _ ⊗≫ (k.hom ▷ H₁ ≫ K₀ ◁ h.hom) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by bicategory
  rw [Iso.trans_assoc, e, ← Iso.trans_assoc, ← readComp_trans, ← readComp_trans, ← readComp_trans,
    ← readComp_trans, Iso.trans_refl, Iso.trans_refl, Iso.trans_refl]

/-- The inverse reading of a composite with identities is coherence. -/
theorem core_readDrop_inv {a b c : Q} (f : a ⟶ b) (g : b ⟶ c) :
    (readDrop f g).inv ≫ 𝟙 _ = 𝟙 (f ≫ g) ⊗≫ 𝟙 (𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c) := by
  simp only [readDrop, Iso.trans_inv, whiskerLeftIso_inv]
  bicategory

/-- The image of an identity disappears between two readings. -/
theorem core_refl_map₂' {P : Type u₁} [Bicategory.{w₁, v₁} P] (G : P ⥤ᵖ Q) {x y : P}
    {z : x ⟶ y} {T W : G.obj x ⟶ G.obj y} (t : T ≅ G.map z) (u : G.map z ≅ W) {i : z ≅ z}
    (hi : i = Iso.refl z) : t ≪≫ G.map₂Iso i ≪≫ u = t ≪≫ u :=
  (Iso.trans_assoc _ _ _).symm.trans (core_refl_map₂ G t u hi)

/-- A reading of a threefold composite read further. -/
theorem Reads.transComp₃ {a b c d a' b' : Q} {x₁ x₁' x₁'' : a ⟶ b} {x₂ x₂' x₂'' : b ⟶ c}
    {x₃ x₃' x₃'' : c ⟶ d} {y₁ y₁' y₁'' : a ⟶ a'} {y₂ y₂' y₂'' : a' ⟶ b'}
    {y₃ y₃' y₃'' : b' ⟶ d} {η : x₁ ≫ x₂ ≫ x₃ ⟶ y₁ ≫ y₂ ≫ y₃} {i₁ : x₁ ≅ x₁'} {i₂ : x₂ ≅ x₂'}
    {i₃ : x₃ ≅ x₃'} {j₁ : y₁ ≅ y₁'} {j₂ : y₂ ≅ y₂'} {j₃ : y₃ ≅ y₃'}
    {η' : x₁' ≫ x₂' ≫ x₃' ⟶ y₁' ≫ y₂' ≫ y₃'} {i₁' : x₁' ≅ x₁''} {i₂' : x₂' ≅ x₂''}
    {i₃' : x₃' ≅ x₃''} {j₁' : y₁' ≅ y₁''} {j₂' : y₂' ≅ y₂''} {j₃' : y₃' ≅ y₃''}
    {η'' : x₁'' ≫ x₂'' ≫ x₃'' ⟶ y₁'' ≫ y₂'' ≫ y₃''}
    (h : Reads η (readComp i₁ (readComp i₂ i₃)) (readComp j₁ (readComp j₂ j₃)) η')
    (h' : Reads η' (readComp i₁' (readComp i₂' i₃')) (readComp j₁' (readComp j₂' j₃')) η'') :
    Reads η (readComp (i₁ ≪≫ i₁') (readComp (i₂ ≪≫ i₂') (i₃ ≪≫ i₃')))
      (readComp (j₁ ≪≫ j₁') (readComp (j₂ ≪≫ j₂') (j₃ ≪≫ j₃'))) η'' := by
  rw [readComp_trans i₂, readComp_trans i₁, readComp_trans j₂, readComp_trans j₁]
  exact h.trans h'

end Glue

section Image

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] (G : P ⥤ᵖ Q) {p q r : P}

/-- The image of the unitors reads as the unitors. -/
theorem core_imagePass (f : p ⟶ q) (g : q ⟶ r) :
    Reads (G.map f ◁ (G.mapComp (𝟙 q) g).inv ≫ (G.mapComp f (𝟙 q ≫ g)).inv ≫
        G.map₂ (passTensorCellIso f g).inv ≫ (G.mapComp (𝟙 p) ((f ≫ g) ≫ 𝟙 r)).hom ≫
        G.map (𝟙 p) ◁ (G.mapComp (f ≫ g) (𝟙 r)).hom)
      (readComp (Iso.refl (G.map f)) (readComp (G.mapId q) (Iso.refl (G.map g))))
      (readComp (G.mapId p) (readComp (G.mapComp f g) (G.mapId r)))
      (passTensorCellIso (G.map f) (G.map g)).inv := by
  have e₁ : (G.mapComp (𝟙 p) ((f ≫ g) ≫ 𝟙 r)).hom = G.map₂ (λ_ ((f ≫ g) ≫ 𝟙 r)).hom ≫
      (λ_ _).inv ≫ (G.mapId p).inv ▷ _ := G.mapComp_id_left_hom _
  have e₂ : (G.mapComp (f ≫ g) (𝟙 r)).hom = G.map₂ (ρ_ (f ≫ g)).hom ≫ (ρ_ _).inv ≫
      _ ◁ (G.mapId r).inv := G.mapComp_id_right_hom _
  have e₃ : (G.mapComp (𝟙 q) g).inv = (G.mapId q).hom ▷ _ ≫ (λ_ _).hom ≫
      G.map₂ (λ_ g).inv := G.mapComp_id_left_inv _
  simp only [Reads, readComp, passTensorCellIso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    id_whiskerRight, Category.id_comp, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, e₁, e₂, e₃, Category.assoc, Bicategory.whiskerLeft_comp]
  simp only [Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
    PrelaxFunctor.map₂_id, Bicategory.whiskerLeft_id, Category.id_comp]
  congr 1
  rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
  simp only [← leftUnitor_inv_naturality,
    ← Bicategory.whiskerLeft_comp, Category.assoc, ← PrelaxFunctor.map₂_comp_assoc,
    Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.id_comp]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]

/-- The image of a cell that reads as unitors reads as unitors. -/
theorem core_imageThree {x₁ f : p ⟶ q} {x₂ : q ⟶ q} {x₃ g : q ⟶ r} {y₁ : p ⟶ p} {y₂ : p ⟶ r}
    {y₃ : r ⟶ r} {η : x₁ ≫ x₂ ≫ x₃ ⟶ y₁ ≫ y₂ ≫ y₃} {u₁ : x₁ ≅ f} {u₂ : x₂ ≅ 𝟙 q}
    {u₃ : x₃ ≅ g} {t₁ : y₁ ≅ 𝟙 p} {e : y₂ ≅ f ≫ g} {t₃ : y₃ ≅ 𝟙 r}
    (h : Reads η (readComp u₁ (readComp u₂ u₃)) (readComp t₁ (readComp e t₃))
      (passTensorCellIso f g).inv) :
    Reads (G.map x₁ ◁ (G.mapComp x₂ x₃).inv ≫ (G.mapComp x₁ (x₂ ≫ x₃)).inv ≫ G.map₂ η ≫
        (G.mapComp y₁ (y₂ ≫ y₃)).hom ≫ G.map y₁ ◁ (G.mapComp y₂ y₃).hom)
      (readComp (G.map₂Iso u₁) (readComp (G.map₂Iso u₂ ≪≫ G.mapId q) (G.map₂Iso u₃)))
      (readComp (G.map₂Iso t₁ ≪≫ G.mapId p)
        (readComp (G.map₂Iso e ≪≫ G.mapComp f g) (G.map₂Iso t₃ ≪≫ G.mapId r)))
      (passTensorCellIso (G.map f) (G.map g)).inv := by
  have hm : Reads (G.map₂ η) (G.map₂Iso (readComp u₁ (readComp u₂ u₃)))
      (G.map₂Iso (readComp t₁ (readComp e t₃))) (G.map₂ (passTensorCellIso f g).inv) := by
    unfold Reads at *
    rw [PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp,
      ← PrelaxFunctor.map₂_comp, h]
  have h' := Reads.trans
    (((Reads.inv (core_reads_mapComp G u₂ u₃)).whiskerLeft (ep := G.map₂Iso u₁)).comp
      ((Reads.inv (core_reads_mapComp G u₁ (readComp u₂ u₃))).comp (hm.comp
        ((core_reads_mapComp G t₁ (readComp e t₃)).comp
          ((core_reads_mapComp G e t₃).whiskerLeft (ep := G.map₂Iso t₁))))))
    (core_imagePass G f g)
  simpa only [← readComp_trans, Iso.trans_refl] using h'

end Image

end FarTopology.Fusion
