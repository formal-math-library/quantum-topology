/-
Readings of the squares in the open triangle, over plain cells.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.TriangleCells
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.MonoidalityNatural

/-!
# Reading squares along legs and ends

Readings pass through conjugated squares and changes of legs, and relations of legs may be checked
on read squares.

* `FarTopology.Fusion.Reads.conjSquare`, `FarTopology.Fusion.Reads.changeRight`: the calculus.
* `FarTopology.Fusion.legsComm_iff_of_reads`: relations of legs.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {Q : Type u} [Bicategory.{w, v} Q] {a b c a' b' c' : Q}

section Calculus

/-- Readings have one value. -/
theorem Reads.value_eq {f g f' g' : a ⟶ b} {θ : f ⟶ g} {ef : f ≅ f'} {eg : g ≅ g'}
    {θ' θ'' : f' ⟶ g'} (h : Reads θ ef eg θ') (h' : Reads θ ef eg θ'') : θ' = θ'' :=
  (cancel_epi ef.hom).1 (h.symm.trans h')

variable {u u₀ : a ⟶ a'} {v v₀ : b ⟶ b'} {x x₀ y y₀ : a ⟶ b} {x' x₀' y' y₀' : a' ⟶ b'}
  {eu : u ≅ u₀} {ev : v ≅ v₀} {ex : x ≅ x₀} {ex' : x' ≅ x₀'}

/-- A square conjugated along read isomorphisms of ends reads as the conjugate. -/
theorem Reads.conjSquare {ey : y ≅ y₀} {ey' : y' ≅ y₀'} {n : u ≫ x' ≅ x ≫ v}
    {N : u₀ ≫ x₀' ≅ x₀ ≫ v₀} (hn : Reads n.hom (readComp eu ex') (readComp ex ev) N.hom)
    {e : x ≅ y} {E : x₀ ≅ y₀} (he : Reads e.hom ex ey E.hom) {e' : x' ≅ y'} {E' : x₀' ≅ y₀'}
    (he' : Reads e'.hom ex' ey' E'.hom) :
    Reads (Bicategory.conjSquare n e e').hom (readComp eu ey') (readComp ey ev)
      (Bicategory.conjSquare N E E').hom :=
  (Reads.inv he').whiskerLeft.comp (hn.comp he.whiskerRight)

/-- A square with changed right leg reads as one with changed leg. -/
theorem Reads.changeRight {v₂ v₂' : b ⟶ b'} {ev₂ : v₂ ≅ v₂'} {n : u ≫ x' ≅ x ≫ v}
    {N : u₀ ≫ x₀' ≅ x₀ ≫ v₀} (hn : Reads n.hom (readComp eu ex') (readComp ex ev) N.hom)
    {t : v ≅ v₂} {T : v₀ ≅ v₂'} (ht : Reads t.hom ev ev₂ T.hom) :
    Reads (n ≪≫ whiskerLeftIso x t).hom (readComp eu ex') (readComp ex ev₂)
      (N ≪≫ whiskerLeftIso x₀ T).hom :=
  hn.comp ht.whiskerLeft

/-- A law of squares gives a reading along the ends. -/
theorem reads_of_squareComm {n : u ≫ x' ≅ x ≫ v} {N : u ≫ x₀' ≅ x₀ ≫ v}
    (h : SquareComm n N ex.hom ex'.hom) :
    Reads n.hom (readComp (Iso.refl u) ex') (readComp ex (Iso.refl v)) N.hom := by
  simpa [Reads, readComp, SquareComm] using h.symm

/-- A relation of legs may be checked on read squares. -/
theorem legsComm_iff_of_reads {u₂ u₂₀ : a ⟶ a'} {v₂ v₂₀ : b ⟶ b'} {eu₂ : u₂ ≅ u₂₀}
    {ev₂ : v₂ ≅ v₂₀} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {N : u₀ ≫ x₀' ≅ x₀ ≫ v₀}
    {N' : u₂₀ ≫ x₀' ≅ x₀ ≫ v₂₀} {s : u ⟶ u₂} {t : v ⟶ v₂} {S : u₀ ⟶ u₂₀} {T : v₀ ⟶ v₂₀}
    (hn : Reads n.hom (readComp eu ex') (readComp ex ev) N.hom)
    (hm : Reads m.hom (readComp eu₂ ex') (readComp ex ev₂) N'.hom)
    (hs : Reads s eu eu₂ S) (ht : Reads t ev ev₂ T) :
    LegsComm n m s t ↔ LegsComm N N' S T := by
  have h₁ := (hs.whiskerRight (ep := ex')).comp hm
  have h₂ := hn.comp (ht.whiskerLeft (ep := ex))
  exact ⟨fun h => (h₁.of_eq h.symm rfl).value_eq h₂, fun h => h₁.eq h₂ h⟩

end Calculus

section Cores

variable {o o₁ o₂ o₃ o₄ o₅ : Q}

/-- A composite of tensors of two factors, read. -/
theorem core_readSplit {z : o₂ ⟶ o₃} {z' : o₂ ⟶ o₃} {f f' : o ⟶ o₁} {g g' : o₁ ⟶ o₂}
    {w w' : o ⟶ o₂} {τ : f ≫ g ⟶ w} {θ : w ⟶ w'} {l₁ : f ≅ f'} {l₂ : g ≅ g'}
    {e₁₂ : w ≅ f' ≫ g'} {e₁₂' : w' ≅ f' ≫ g'} (hτ : Reads τ (readComp l₁ l₂) e₁₂ (𝟙 _))
    (hθ : Reads θ e₁₂ e₁₂' (𝟙 _)) {f'' : o ⟶ o₁} {g'' : o₁ ⟶ o₂} (i : f' ≅ f'') (i' : g' ≅ g'')
    (q : z ≅ z') :
    Reads ((α_ f g z).inv ≫ (τ ≫ θ) ▷ z) (readComp (l₁ ≪≫ i) (readComp (l₂ ≪≫ i') q))
      (readComp (e₁₂' ≪≫ readComp i i') q) (α_ f'' g'' z').inv := by
  have h : Reads (τ ≫ θ) (readComp (l₁ ≪≫ i) (l₂ ≪≫ i')) (e₁₂' ≪≫ readComp i i')
      (𝟙 (f'' ≫ g'')) := by
    rw [readComp_trans]
    exact ((hτ.comp hθ).of_eq rfl (Category.comp_id _)).trans Reads.id
  exact (Reads.associator_inv.comp h.whiskerRight).of_eq rfl (by simp)

/-- The end of two identities reads as a unitor. -/
theorem core_readUnitEnd {x : o ⟶ o} {z z' : o ⟶ o₁} (τ : x ≅ 𝟙 o) (e : z ≅ z') :
    Reads (whiskerRightIso τ z ≪≫ λ_ z).hom (readComp τ e) e (λ_ z').hom := by
  simp [Reads, readComp]

/-- The square of a join, from its reading. -/
theorem core_readJoinSquare {S : o ⟶ o₁} {p : o₁ ⟶ o₂} {q : o₂ ⟶ o₃} {W : o₃ ⟶ o₄}
    {p' : o₁ ⟶ o₅} {q' : o₅ ⟶ o₄} (j : p ≫ q ≫ W ≅ p' ≫ q') :
    Bicategory.conjSquare (pasteNat (λ_ S ≪≫ (ρ_ S).symm) (λ_ (p' ≫ q') ≪≫ j.symm ≪≫
        (α_ p q W).symm)) (α_ S p q).symm (α_ S p' q').symm =
      plainJoinSquare j := by
  ext
  simp only [Bicategory.conjSquare, pasteNat, plainJoinSquare, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- The square of a cancellation, from its reading. -/
theorem core_readCancelSquare {x : o ⟶ o₁} {y : o₁ ⟶ o₂} {z : o₂ ⟶ o} {z' : o₂ ⟶ o}
    {e₀ : o ⟶ o₃} {g : o₂ ⟶ o₄} {w : o₄ ⟶ o₃} (K : x ≫ y ≫ z ≅ 𝟙 o) (t : z ≅ z')
    (jn : z' ≫ e₀ ≅ g ≫ w) {n : z ≫ e₀ ≅ g ≫ w} (hn : whiskerRightIso t e₀ ≪≫ jn = n) :
    Bicategory.conjSquare (pasteNat ((λ_ (𝟙 o) ≪≫ K.symm ≪≫ (α_ x y z).symm) ≪≫
        whiskerLeftIso (x ≫ y) t) jn) (Iso.refl _) (λ_ e₀) =
      plainCancelSquare K n := by
  subst hn
  ext
  simp only [Bicategory.conjSquare, pasteNat, plainCancelSquare, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- The square of a right unit cell, read. -/
theorem core_readRightCell {p₀ : o ⟶ o} {s s' : o ⟶ o₁} {i i' : o₁ ⟶ o₂} {z : o₂ ⟶ o}
    (Δ : s ≫ i ≫ z ≅ p₀) (e₀ : p₀ ≅ 𝟙 o) (e₁ : s ≅ s') (e₂ : i ≅ i') :
    Reads (ρ_ p₀ ≪≫ Δ.symm ≪≫ (α_ s i z).symm).hom (readComp e₀ (Iso.refl (𝟙 o)))
      (readComp (readComp e₁ e₂) (Iso.refl z))
      (λ_ (𝟙 o) ≪≫ ((readComp e₁ (readComp e₂ (Iso.refl z))).symm ≪≫ Δ ≪≫ e₀).symm ≪≫
        (α_ s' i' z).symm).hom := by
  simp only [Reads, readComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    Bicategory.whiskerLeft_id, Category.comp_id]
  calc
    _ = (ρ_ p₀).hom ≫ (e₀.hom ≫ e₀.inv) ≫ Δ.inv ≫ (α_ s i z).inv ≫
          ((e₁.hom ▷ i) ≫ s' ◁ e₂.hom) ▷ z := by simp
    _ = _ := by bicategory

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] (G : P ⥤ᵖ Q) {n n₁ n₂ : P}

/-- The image of the square of a left unit cell, read. -/
theorem core_readLeftCell {p₀ : n ⟶ n} {s s' : n ⟶ n₁} {i i' : n₁ ⟶ n₂} {z : n₂ ⟶ n}
    (Γ : p₀ ≅ s ≫ i ≫ z) (e₀ : p₀ ≅ 𝟙 n) (e₁ : s ≅ s') (e₂ : i ≅ i') :
    Reads (G.mapSquare (ρ_ p₀ ≪≫ Γ ≪≫ (α_ s i z).symm)).hom
      (readComp (G.map₂Iso e₀ ≪≫ G.mapId n) (G.mapId n))
      (readComp (G.mapComp s i ≪≫ readComp (G.map₂Iso e₁) (G.map₂Iso e₂)) (Iso.refl (G.map z)))
      (λ_ (𝟙 (G.obj n)) ≪≫ ((G.mapComp₃ s' i' z).symm ≪≫
          G.map₂Iso ((readComp e₁ (readComp e₂ (Iso.refl z))).symm ≪≫ Γ.symm ≪≫ e₀) ≪≫
          G.mapId n).symm ≪≫ (α_ _ _ _).symm).hom := by
  simp only [Reads, readComp, Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_right_unitor, Category.assoc]
  simp only [comp_whiskerRight, whisker_assoc, Bicategory.whiskerLeft_id, Category.comp_id,
    Iso.inv_hom_id_assoc, id_whiskerLeft, unitors_inv_equal, unitors_equal, PrelaxFunctor.map₂_id,
    Category.id_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
  have h₁ : (G.mapId n).hom ▷ G.map (𝟙 n) ≫ (λ_ (G.map (𝟙 n))).hom =
      G.map (𝟙 n) ◁ (G.mapId n).hom ≫ (ρ_ (G.map (𝟙 n))).hom := by
    rw [← cancel_mono (G.mapId n).hom, Category.assoc, Category.assoc, ← leftUnitor_naturality,
      ← whisker_exchange_assoc, ← rightUnitor_naturality, unitors_equal]
  rw [reassoc_of% h₁, ← whisker_exchange_assoc, rightUnitor_naturality_assoc,
    ← Category.assoc (G.map₂ e₀.hom), G.map₂_hom_inv, Category.id_comp,
    G.mapComp_assoc_left_hom_assoc, ← Category.assoc (G.map₂ (α_ s i z).inv), G.map₂_inv_hom,
    Category.id_comp]
  congr 4
  rw [← whisker_exchange_assoc]
  simp

end Cores

end FarTopology.Fusion
