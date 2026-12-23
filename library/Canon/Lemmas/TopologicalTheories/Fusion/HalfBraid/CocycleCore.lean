/-
The two sides of the cocycle law of a passing, over plain cells.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Composites
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Pentagon

/-!
# The cocycle law from readings of its cells

Both pastings of the cocycle law read as one regrouping of three passed factors when the
pentagonators read as coherence, the naturality squares of the associators as identity squares and
the monoidality cells as unitors.

* `FarTopology.Fusion.core_reads_cocycleA`, `FarTopology.Fusion.core_reads_cocycleB`: the two sides.
-/

universe w₂ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace FarTopology.Fusion

open OppEnd (cohThreeTwo cohTwoThree)

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o₀ o₁ o₂ o₃ : Q}

/-- Three factors passed in turn, the last two grouped. -/
abbrev passCocycle {p : o₀ ⟶ o₁} {q₁ : o₁ ⟶ o₂} {r₁ : o₂ ⟶ o₃} {w : o₁ ⟶ o₃}
    (μ : w ≅ q₁ ≫ r₁) :
    𝟙 o₀ ≫ 𝟙 o₀ ≫ ((p ≫ q₁) ≫ r₁) ≫ 𝟙 o₃ ≫ 𝟙 o₃ ⟶
      p ≫ 𝟙 o₁ ≫ 𝟙 o₁ ≫ 𝟙 o₁ ≫ w ≫ 𝟙 o₃ :=
  𝟙 _ ⊗≫ p ◁ μ.inv ⊗≫ 𝟙 _

/-- The coherence between three identities and two, as an isomorphism. -/
abbrev cohThreeTwoIso (o : Q) : 𝟙 o ≫ 𝟙 o ≫ 𝟙 o ≅ 𝟙 o ≫ 𝟙 o :=
  Iso.refl (𝟙 o ≫ 𝟙 o ≫ 𝟙 o) ≪⊗≫ Iso.refl (𝟙 o ≫ 𝟙 o)

/-- An inverse pentagon reads as coherence. -/
theorem core_reads_pentagonInv {o : Q} {f₀ f₁ f₂ g₀ g₁ : o ⟶ o} {π : f₀ ≫ f₁ ≫ f₂ ≅ g₀ ≫ g₁}
    {a₀ : f₀ ≅ 𝟙 o} {a₁ : f₁ ≅ 𝟙 o} {a₂ : f₂ ≅ 𝟙 o} {b₀ : g₀ ≅ 𝟙 o} {b₁ : g₁ ≅ 𝟙 o}
    (h : Reads π.hom (readComp a₀ (readComp a₁ a₂)) (readComp b₀ b₁) (cohThreeTwo o)) :
    Reads π.inv (readComp b₀ b₁) (readComp a₀ (readComp a₁ a₂))
      (𝟙 (𝟙 o ≫ 𝟙 o) ⊗≫ 𝟙 (𝟙 o ≫ 𝟙 o ≫ 𝟙 o)) := by
  refine (Reads.inv (η' := cohThreeTwoIso o) (h.of_eq rfl ?_)).of_eq rfl ?_
  · simp only [cohThreeTwoIso, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]; bicategory
  · simp only [cohThreeTwoIso, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv]; bicategory

/-- The inverse of a square that reads as a plain identity square. -/
theorem core_reads_idSquareInv {p q : Q} {v v' u : p ⟶ q} {j : p ⟶ p} {j' : q ⟶ q} {e : v ≅ u}
    {e' : v' ≅ u} {ej : j ≅ 𝟙 p} {ej' : j' ≅ 𝟙 q} {N : v ≫ j' ≅ j ≫ v'}
    (h : Reads N.hom (readComp e ej') (readComp ej e') ((ρ_ u).hom ≫ (λ_ u).inv)) :
    Reads N.inv (readComp ej e') (readComp e ej') ((λ_ u).hom ≫ (ρ_ u).inv) :=
  Reads.inv (η' := ρ_ u ≪≫ (λ_ u).symm) h

set_option maxHeartbeats 1000000 in
-- The pasting has some thirty factors, whose types are unified step by step.
/-- **The side of the cocycle law through the cell at a grouped pair.** -/
theorem core_reads_cocycleA {s₁ s₂ g₀ u₁ u₂ : o₀ ⟶ o₀} {H₁ H₂ : o₀ ⟶ o₃}
    {s₄ s₅ t₁ t₂ t₃ : o₃ ⟶ o₃} {F G₁ : o₀ ⟶ o₁} {v₁ v₂ g₂ g₃ g₄ : o₁ ⟶ o₁} {G₅ : o₁ ⟶ o₃}
    {p : o₀ ⟶ o₁} {q₁ : o₁ ⟶ o₂} {r₁ : o₂ ⟶ o₃} {w : o₁ ⟶ o₃} (μ : w ≅ q₁ ≫ r₁)
    {es₁ : s₁ ≅ 𝟙 o₀} {es₂ : s₂ ≅ 𝟙 o₀} {eg₀ : g₀ ≅ 𝟙 o₀} {eu₁ : u₁ ≅ 𝟙 o₀} {eu₂ : u₂ ≅ 𝟙 o₀}
    {eH₁ : H₁ ≅ (p ≫ q₁) ≫ r₁} {eH₂ : H₂ ≅ p ≫ w} {es₄ : s₄ ≅ 𝟙 o₃} {es₅ : s₅ ≅ 𝟙 o₃}
    {et₁ : t₁ ≅ 𝟙 o₃} {et₂ : t₂ ≅ 𝟙 o₃} {et₃ : t₃ ≅ 𝟙 o₃} {eF : F ≅ p} {eG₁ : G₁ ≅ p}
    {ev₁ : v₁ ≅ 𝟙 o₁} {ev₂ : v₂ ≅ 𝟙 o₁} {eg₂ : g₂ ≅ 𝟙 o₁} {eg₃ : g₃ ≅ 𝟙 o₁} {eg₄ : g₄ ≅ 𝟙 o₁}
    {eG₅ : G₅ ≅ w}
    {π₁ : t₁ ≫ t₂ ≫ t₃ ≅ s₄ ≫ s₅} {n₀ : g₀ ≫ H₂ ≅ H₁ ≫ t₁}
    {π₂ : s₁ ≫ s₂ ≫ g₀ ≅ u₁ ≫ u₂} {R₁ : u₂ ≫ H₂ ≫ t₂ ≅ F ≫ v₂ ≫ G₅}
    {N₁ : G₁ ≫ v₁ ≅ u₁ ≫ F} {π₃ : g₂ ≫ g₃ ≫ g₄ ≅ v₁ ≫ v₂}
    (h₁ : Reads π₁.hom (readComp et₁ (readComp et₂ et₃)) (readComp es₄ es₅) (cohThreeTwo o₃))
    (hn : Reads n₀.hom (readComp eg₀ eH₂) (readComp eH₁ et₁)
      ((λ_ (p ≫ w)).hom ≫ p ◁ μ.hom ≫ (α_ p q₁ r₁).inv ≫ (ρ_ ((p ≫ q₁) ≫ r₁)).inv))
    (h₂ : Reads π₂.hom (readComp es₁ (readComp es₂ eg₀)) (readComp eu₁ eu₂) (cohThreeTwo o₀))
    (hR : Reads R₁.hom (readComp eu₂ (readComp eH₂ et₂)) (readComp eF (readComp ev₂ eG₅))
      (passTensorCell p w))
    (hN : Reads N₁.hom (readComp eG₁ ev₁) (readComp eu₁ eF) ((ρ_ p).hom ≫ (λ_ p).inv))
    (h₃ : Reads π₃.hom (readComp eg₂ (readComp eg₃ eg₄)) (readComp ev₁ ev₂) (cohThreeTwo o₁)) :
    Reads (𝟙 _ ⊗≫ (s₁ ≫ s₂ ≫ H₁) ◁ π₁.inv ⊗≫
        ((s₁ ≫ s₂) ◁ n₀.inv) ▷ (t₂ ≫ t₃) ⊗≫ π₂.hom ▷ (H₂ ≫ t₂ ≫ t₃) ⊗≫
        (u₁ ◁ R₁.hom) ▷ t₃ ⊗≫ N₁.inv ▷ (v₂ ≫ G₅ ≫ t₃) ⊗≫
        (G₁ ◁ π₃.inv) ▷ (G₅ ≫ t₃) ⊗≫ 𝟙 _)
      (readComp es₁ (readComp es₂ (readComp eH₁ (readComp es₄ es₅))))
      (readComp eG₁ (readComp eg₂ (readComp eg₃ (readComp eg₄ (readComp eG₅ et₃)))))
      (passCocycle μ) := by
  have hn' : Reads n₀.inv (readComp eH₁ et₁) (readComp eg₀ eH₂)
      (ρ_ ((p ≫ q₁) ≫ r₁) ≪≫ α_ p q₁ r₁ ≪≫ whiskerLeftIso p μ.symm ≪≫ (λ_ (p ≫ w)).symm).hom :=
    Reads.inv (η' := (λ_ (p ≫ w)) ≪≫ whiskerLeftIso p μ ≪≫ (α_ p q₁ r₁).symm ≪≫
      (ρ_ ((p ≫ q₁) ≫ r₁)).symm) hn |>.of_eq rfl (by simp)
  have hN' := core_reads_idSquareInv hN
  have h₁' := core_reads_pentagonInv h₁
  have h₃' := core_reads_pentagonInv h₃
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
    Category.comp_id, id_whiskerRight]
  apply Reads.of_eq (e := rfl)
  case' h =>
    repeat' first
      | exact h₁'
      | exact hn'
      | exact h₂
      | exact hR
      | exact hN'
      | exact h₃'
      | with_reducible apply Reads.comp
      | with_reducible apply Reads.whiskerLeft
      | with_reducible apply Reads.whiskerRight
      | exact Reads.associator
      | exact Reads.associator_inv
  simp only [passTensorCell, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
-- The pasting has some thirty factors, whose types are unified step by step.
/-- **The side of the cocycle law through the cells at the pairs in turn.** -/
theorem core_reads_cocycleB {s₁ s₂ : o₀ ⟶ o₀} {H₁ : o₀ ⟶ o₃} {s₄ s₅ t₃ : o₃ ⟶ o₃}
    {K₁ : o₀ ⟶ o₂} {k₂ k₄ l₁ l₂ l₃ : o₂ ⟶ o₂} {K₃ K₅ : o₂ ⟶ o₃} {G₁ : o₀ ⟶ o₁}
    {g₂ g₃ g₄ : o₁ ⟶ o₁} {J₃ J₅ : o₁ ⟶ o₂} {G₅ : o₁ ⟶ o₃}
    {p : o₀ ⟶ o₁} {q₁ : o₁ ⟶ o₂} {r₁ : o₂ ⟶ o₃} {w : o₁ ⟶ o₃} (μ : w ≅ q₁ ≫ r₁)
    {es₁ : s₁ ≅ 𝟙 o₀} {es₂ : s₂ ≅ 𝟙 o₀} {eH₁ : H₁ ≅ (p ≫ q₁) ≫ r₁} {es₄ : s₄ ≅ 𝟙 o₃}
    {es₅ : s₅ ≅ 𝟙 o₃} {et₃ : t₃ ≅ 𝟙 o₃} {eK₁ : K₁ ≅ p ≫ q₁} {ek₂ : k₂ ≅ 𝟙 o₂}
    {ek₄ : k₄ ≅ 𝟙 o₂} {el₁ : l₁ ≅ 𝟙 o₂} {el₂ : l₂ ≅ 𝟙 o₂} {el₃ : l₃ ≅ 𝟙 o₂}
    {eK₃ : K₃ ≅ r₁} {eK₅ : K₅ ≅ r₁} {eG₁ : G₁ ≅ p} {eg₂ : g₂ ≅ 𝟙 o₁} {eg₃ : g₃ ≅ 𝟙 o₁}
    {eg₄ : g₄ ≅ 𝟙 o₁} {eJ₃ : J₃ ≅ q₁} {eJ₅ : J₅ ≅ q₁} {eG₅ : G₅ ≅ w}
    {R₂ : s₂ ≫ H₁ ≫ s₄ ≅ K₁ ≫ k₂ ≫ K₃} {N₂ : K₃ ≫ s₅ ≅ k₄ ≫ K₅}
    {π₄ : l₁ ≫ l₂ ≫ l₃ ≅ k₂ ≫ k₄} {R₃ : s₁ ≫ K₁ ≫ l₁ ≅ G₁ ≫ g₂ ≫ J₃}
    {N₃ : J₃ ≫ l₂ ≅ g₃ ≫ J₅} {R₄ : J₅ ≫ l₃ ≫ K₅ ≅ g₄ ≫ G₅ ≫ t₃}
    (hR₂ : Reads R₂.hom (readComp es₂ (readComp eH₁ es₄)) (readComp eK₁ (readComp ek₂ eK₃))
      (passTensorCell (p ≫ q₁) r₁))
    (hN₂ : Reads N₂.hom (readComp eK₃ es₅) (readComp ek₄ eK₅) ((ρ_ r₁).hom ≫ (λ_ r₁).inv))
    (h₄ : Reads π₄.hom (readComp el₁ (readComp el₂ el₃)) (readComp ek₂ ek₄) (cohThreeTwo o₂))
    (hR₃ : Reads R₃.hom (readComp es₁ (readComp eK₁ el₁)) (readComp eG₁ (readComp eg₂ eJ₃))
      (passTensorCell p q₁))
    (hN₃ : Reads N₃.hom (readComp eJ₃ el₂) (readComp eg₃ eJ₅) ((ρ_ q₁).hom ≫ (λ_ q₁).inv))
    (hR₄ : Reads R₄.hom (readComp eJ₅ (readComp el₃ eK₅)) (readComp eg₄ (readComp eG₅ et₃))
      (𝟙 (q₁ ≫ 𝟙 o₂ ≫ r₁) ⊗≫ μ.inv ⊗≫ 𝟙 (𝟙 o₁ ≫ w ≫ 𝟙 o₃))) :
    Reads (𝟙 _ ⊗≫ (s₁ ◁ R₂.hom) ▷ s₅ ⊗≫ (s₁ ≫ K₁ ≫ k₂) ◁ N₂.hom ⊗≫
        ((s₁ ≫ K₁) ◁ π₄.inv) ▷ K₅ ⊗≫ R₃.hom ▷ (l₂ ≫ l₃ ≫ K₅) ⊗≫
        ((G₁ ≫ g₂) ◁ N₃.hom) ▷ (l₃ ≫ K₅) ⊗≫ (G₁ ≫ g₂ ≫ g₃) ◁ R₄.hom ⊗≫ 𝟙 _)
      (readComp es₁ (readComp es₂ (readComp eH₁ (readComp es₄ es₅))))
      (readComp eG₁ (readComp eg₂ (readComp eg₃ (readComp eg₄ (readComp eG₅ et₃)))))
      (passCocycle μ) := by
  have h₄' := core_reads_pentagonInv h₄
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
    Category.comp_id, id_whiskerRight]
  apply Reads.of_eq (e := rfl)
  case' h =>
    repeat' first
      | exact hR₂
      | exact hN₂
      | exact h₄'
      | exact hR₃
      | exact hN₃
      | exact hR₄
      | with_reducible apply Reads.comp
      | with_reducible apply Reads.whiskerLeft
      | with_reducible apply Reads.whiskerRight
      | exact Reads.associator
      | exact Reads.associator_inv
  simp only [passTensorCell]
  bicategory

end FarTopology.Fusion
