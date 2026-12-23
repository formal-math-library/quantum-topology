/-
A hexagon cell followed by an associator, and its image.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCells
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCore
import Canon.Lemmas.Bicategory.MateSquare

/-!
# Hexagon cells followed by an associator

A cell `p ≫ b ≫ q ≅ t ≫ u₁ ≫ u₂` with `q` right adjoint inverse to `l` gives
`p ≫ b ≅ t ≫ u₁ ≫ u₂ ≫ l`; followed by `q` it is the cell again. The construction commutes with
pseudofunctors.

* `FarTopology.Fusion.appendLeg`: the construction.
* `FarTopology.Fusion.appendLeg_whiskerRight`: following it by `q`.
* `FarTopology.Fusion.map_appendLeg`: its image.
* `FarTopology.Fusion.core_shuffle`: a shuffle equation written with appended legs.
* `FarTopology.Fusion.core_closed`: a descended cell as a composite, from a shuffle equation.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {a b c d a' e : B} {p : a ⟶ b} {f : b ⟶ c}
  {q : c ⟶ d} {l : d ⟶ c} {t : a ⟶ a'} {u₁ : a' ⟶ e} {u₂ : e ⟶ d}

/-- A cell with a cancelling pair inserted on the right. -/
def appendLeg (ε : q ≫ l ≅ 𝟙 c) (h : p ≫ f ≫ q ≅ t ≫ u₁ ≫ u₂) :
    p ≫ f ≅ t ≫ u₁ ≫ u₂ ≫ l :=
  whiskerLeftIso p ((ρ_ f).symm ≪≫ whiskerLeftIso f ε.symm ≪≫ (α_ f q l).symm) ≪≫
    (α_ p (f ≫ q) l).symm ≪≫ whiskerRightIso h l ≪≫ α_ t (u₁ ≫ u₂) l ≪≫
      whiskerLeftIso t (α_ u₁ u₂ l)

/-- The appended leg cancels against its inverse. -/
theorem appendLeg_whiskerRight (η : 𝟙 d ≅ l ≫ q) (ε : q ≫ l ≅ 𝟙 c)
    (adj : Bicategory.Adjunction l q) (hu : adj.unit = η.hom) (hc : adj.counit = ε.hom)
    (h : p ≫ f ≫ q ≅ t ≫ u₁ ≫ u₂) :
    (appendLeg ε h).hom ▷ q ⊗≫ (t ≫ u₁ ≫ u₂) ◁ η.inv ⊗≫ 𝟙 (t ≫ u₁ ≫ u₂) =
      𝟙 ((p ≫ f) ≫ q) ⊗≫ h.hom := by
  have z : 𝟙 c ◁ 𝟙 q ⊗≫ ε.inv ▷ q ⊗≫ q ◁ η.inv ⊗≫ 𝟙 q = 𝟙 (𝟙 c ≫ q) ⊗≫ 𝟙 q := by
    have h₁ := adj.right_triangle
    rw [hu, hc] at h₁
    have h₂ : rightZigzag η.hom ε.hom ≫ (𝟙 _ ⊗≫ ε.inv ▷ q ⊗≫ q ◁ η.inv ⊗≫ 𝟙 (q ≫ 𝟙 d)) =
        𝟙 (q ≫ 𝟙 d) := by
      calc
        _ = 𝟙 _ ⊗≫ q ◁ η.hom ⊗≫ (ε.hom ≫ ε.inv) ▷ q ⊗≫ q ◁ η.inv ⊗≫ 𝟙 (q ≫ 𝟙 d) := by
          rw [rightZigzag]; bicategory
        _ = 𝟙 _ ⊗≫ q ◁ (η.hom ≫ η.inv) ⊗≫ 𝟙 (q ≫ 𝟙 d) := by rw [Iso.hom_inv_id]; bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
    rw [h₁, Category.assoc] at h₂
    calc
      _ = 𝟙 (𝟙 c ≫ q) ⊗≫ ((ρ_ q).hom ≫ (λ_ q).inv ≫ (𝟙 (𝟙 c ≫ q) ⊗≫ ε.inv ▷ q ⊗≫
            q ◁ η.inv ⊗≫ 𝟙 (q ≫ 𝟙 d))) ⊗≫ 𝟙 q := by
        bicategory
      _ = _ := by rw [h₂]; bicategory
  simp only [appendLeg, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 ((p ≫ f) ≫ q) ⊗≫ (p ≫ f) ◁ ε.inv ▷ q ⊗≫ (h.hom ▷ (l ≫ q) ≫
          (t ≫ u₁ ≫ u₂) ◁ η.inv) ⊗≫ 𝟙 (t ≫ u₁ ≫ u₂) := by bicategory
    _ = 𝟙 ((p ≫ f) ≫ q) ⊗≫ (p ≫ f) ◁ (𝟙 c ◁ 𝟙 q ⊗≫ ε.inv ▷ q ⊗≫ q ◁ η.inv ⊗≫ 𝟙 q) ⊗≫
          h.hom ⊗≫ 𝟙 (t ≫ u₁ ≫ u₂) := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [z]; bicategory

/-- The image of an appended leg is the appended image. -/
theorem map_appendLeg {D : Type u₁} [Bicategory.{w₁, v₁} D] (G : B ⥤ᵖ D) (ε : q ≫ l ≅ 𝟙 c)
    (h : p ≫ f ≫ q ≅ t ≫ u₁ ≫ u₂) :
    (G.mapComp p f).inv ≫ G.map₂ (appendLeg ε h).hom ≫ (G.mapComp t (u₁ ≫ u₂ ≫ l)).hom ≫
        G.map t ◁ (G.mapComp₃ u₁ u₂ l).hom =
      (appendLeg (G.mapCounitIso ε) (mapIso3 G h)).hom := by
  have hρ : ∀ {x y : B} (g : x ⟶ y), G.map₂ (ρ_ g).inv =
      (ρ_ (G.map g)).inv ≫ G.map g ◁ (G.mapId y).inv ≫ (G.mapComp g (𝟙 y)).inv := fun g => by
    rw [G.mapComp_id_right_inv]; simp
  simp [appendLeg, mapIso3, Pseudofunctor.mapCounitIso, Pseudofunctor.mapComp₃,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, hρ, SymBicatComp.core_map₂_associator_inv,
    whisker_exchange_assoc]

section Shuffle

variable {o O Q U' U₁ E O' O'' t₀ t₁ t₂ P R S W' T A₂ Z Z' : B}
  {p₀ : o ⟶ O} {p₄ : O ⟶ Q} {bb₀ : Q ⟶ U'} {ql : U' ⟶ U₁} {lq : U₁ ⟶ U'} {Q₁ : U₁ ⟶ E}
  {th₃ : O ⟶ O'} {v₃' : O' ⟶ O''} {w₃ : O'' ⟶ U₁}
  {th₂ : o ⟶ t₀} {v₁ : t₀ ⟶ t₁} {v₂ : t₁ ⟶ t₂} {v₃ : t₂ ⟶ O''} {P' : t₀ ⟶ O'}
  {r₀ : o ⟶ P} {r₁ : P ⟶ R} {bb : R ⟶ S} {z₁ : S ⟶ Z} {l₂ : Z ⟶ S} {z₂ : Z ⟶ E}
  {g₁ : P ⟶ W'} {g₂ : W' ⟶ T} {g₃ : T ⟶ Z} {f₂ : t₁ ⟶ A₂} {k : W' ⟶ A₂} {kl : A₂ ⟶ W'}
  {k₂ : A₂ ⟶ Z'} {k₃ : Z' ⟶ a'} {f₂' : t₂ ⟶ Z'} {w : T ⟶ a'} {w' : a' ⟶ E} {χc : t₀ ⟶ W'}

/-- A shuffle equation, written with appended legs. -/
theorem core_shuffle {C : r₀ ≫ r₁ ≫ bb ≫ z₁ ≫ z₂ ⟶ p₀ ≫ p₄ ≫ bb₀ ≫ ql ≫ Q₁}
    (η₁ : 𝟙 U₁ ≅ lq ≫ ql) (ε₁ : ql ≫ lq ≅ 𝟙 U') (adj₁ : Bicategory.Adjunction lq ql)
    (hu₁ : adj₁.unit = η₁.hom) (hc₁ : adj₁.counit = ε₁.hom)
    (η₂ : 𝟙 Z ≅ l₂ ≫ z₁) (ε₂ : z₁ ≫ l₂ ≅ 𝟙 S) (adj₂ : Bicategory.Adjunction l₂ z₁)
    (hu₂ : adj₂.unit = η₂.hom) (hc₂ : adj₂.counit = ε₂.hom)
    (ηk : 𝟙 A₂ ≅ kl ≫ k) (εk : k ≫ kl ≅ 𝟙 W') (adjk : Bicategory.Adjunction kl k)
    (huk : adjk.unit = ηk.hom) (hck : adjk.counit = εk.hom)
    (h₁ : p₄ ≫ bb₀ ≫ ql ≅ th₃ ≫ v₃' ≫ w₃) (nP : p₀ ≫ th₃ ≅ th₂ ≫ P')
    (conj₁ : (v₁ ≫ v₂) ≫ v₃ ≅ P' ≫ v₃')
    (h₂ : r₁ ≫ bb ≫ z₁ ≅ g₁ ≫ g₂ ≫ g₃) (hG : r₀ ≫ g₁ ≫ k ≅ th₂ ≫ v₁ ≫ f₂)
    (An : r₀ ≫ g₁ ≅ th₂ ≫ χc) (spl : χc ≅ v₁ ≫ f₂ ≫ kl)
    (hA : An.hom ≫ th₂ ◁ spl.hom = (appendLeg εk hG).hom)
    (n₁ : g₃ ≫ z₂ ≅ w ≫ w') (conj₂ : (k ≫ k₂) ≫ k₃ ≅ g₂ ≫ w) (n₂ : f₂ ≫ k₂ ≅ v₂ ≫ f₂')
    (hex₃ : v₃ ≫ w₃ ≫ Q₁ ≅ f₂' ≫ k₃ ≫ w')
    (sh : C ⊗≫ p₀ ◁ h₁.hom ▷ Q₁ ⊗≫ nP.hom ▷ (v₃' ≫ w₃ ≫ Q₁) ⊗≫
        th₂ ◁ conj₁.inv ▷ (w₃ ≫ Q₁) ⊗≫ 𝟙 (th₂ ≫ v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁) =
      𝟙 (r₀ ≫ r₁ ≫ bb ≫ z₁ ≫ z₂) ⊗≫ r₀ ◁ h₂.hom ▷ z₂ ⊗≫ (r₀ ≫ g₁ ≫ g₂) ◁ n₁.hom ⊗≫
        (r₀ ≫ g₁) ◁ conj₂.inv ▷ w' ⊗≫ hG.hom ▷ (k₂ ≫ k₃ ≫ w') ⊗≫
        (th₂ ≫ v₁) ◁ n₂.hom ▷ (k₃ ≫ w') ⊗≫ (th₂ ≫ v₁ ≫ v₂) ◁ hex₃.inv ⊗≫
        𝟙 (th₂ ≫ v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁)) :
    C ⊗≫ p₀ ◁ (appendLeg ε₁ h₁).hom ▷ (ql ≫ Q₁) ⊗≫
        (p₀ ≫ th₃) ◁ (v₃' ≫ w₃) ◁ η₁.inv ▷ Q₁ ⊗≫ nP.hom ▷ ((v₃' ≫ w₃) ≫ Q₁) ⊗≫
        th₂ ◁ conj₁.inv ▷ (w₃ ≫ Q₁) ⊗≫ 𝟙 (th₂ ≫ v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁) =
      𝟙 (r₀ ≫ r₁ ≫ bb ≫ z₁ ≫ z₂) ⊗≫ r₀ ◁ (appendLeg ε₂ h₂).hom ▷ (z₁ ≫ z₂) ⊗≫
        An.hom ▷ ((g₂ ≫ g₃ ≫ l₂) ≫ z₁ ≫ z₂) ⊗≫
        th₂ ◁ spl.hom ▷ ((g₂ ≫ g₃ ≫ l₂) ≫ z₁ ≫ z₂) ⊗≫
        (th₂ ≫ v₁ ≫ f₂ ≫ kl ≫ g₂ ≫ g₃) ◁ η₂.inv ▷ z₂ ⊗≫
        (th₂ ≫ v₁ ≫ f₂ ≫ kl ≫ g₂) ◁ n₁.hom ⊗≫
        (th₂ ≫ v₁ ≫ f₂ ≫ kl) ◁ conj₂.inv ▷ w' ⊗≫
        (th₂ ≫ v₁ ≫ f₂) ◁ ηk.inv ▷ (k₂ ≫ k₃ ≫ w') ⊗≫
        (th₂ ≫ v₁) ◁ n₂.hom ▷ (k₃ ≫ w') ⊗≫ (th₂ ≫ v₁ ≫ v₂) ◁ hex₃.inv ⊗≫
        𝟙 (th₂ ≫ v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁) := by
  have e₁ := appendLeg_whiskerRight η₁ ε₁ adj₁ hu₁ hc₁ h₁
  have e₂ := appendLeg_whiskerRight η₂ ε₂ adj₂ hu₂ hc₂ h₂
  have eₖ := appendLeg_whiskerRight ηk εk adjk huk hck hG
  calc
    _ = C ⊗≫ p₀ ◁ ((appendLeg ε₁ h₁).hom ▷ ql ⊗≫ (th₃ ≫ v₃' ≫ w₃) ◁ η₁.inv ⊗≫
          𝟙 (th₃ ≫ v₃' ≫ w₃)) ▷ Q₁ ⊗≫ nP.hom ▷ (v₃' ≫ w₃ ≫ Q₁) ⊗≫
          th₂ ◁ conj₁.inv ▷ (w₃ ≫ Q₁) ⊗≫ 𝟙 _ := by bicategory
    _ = C ⊗≫ p₀ ◁ h₁.hom ▷ Q₁ ⊗≫ nP.hom ▷ (v₃' ≫ w₃ ≫ Q₁) ⊗≫
          th₂ ◁ conj₁.inv ▷ (w₃ ≫ Q₁) ⊗≫ 𝟙 (th₂ ≫ v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁) := by
      rw [e₁]; bicategory
    _ = 𝟙 _ ⊗≫ r₀ ◁ h₂.hom ▷ z₂ ⊗≫ (r₀ ≫ g₁ ≫ g₂) ◁ n₁.hom ⊗≫
          (r₀ ≫ g₁) ◁ conj₂.inv ▷ w' ⊗≫
          (𝟙 ((r₀ ≫ g₁) ≫ k) ⊗≫ hG.hom) ▷ (k₂ ≫ k₃ ≫ w') ⊗≫
          (th₂ ≫ v₁) ◁ n₂.hom ▷ (k₃ ≫ w') ⊗≫ (th₂ ≫ v₁ ≫ v₂) ◁ hex₃.inv ⊗≫ 𝟙 _ := by
      rw [sh]; bicategory
    _ = 𝟙 _ ⊗≫ r₀ ◁ h₂.hom ▷ z₂ ⊗≫ (r₀ ≫ g₁ ≫ g₂) ◁ n₁.hom ⊗≫
          (((r₀ ≫ g₁) ◁ (conj₂.inv ▷ w') ≫
            (appendLeg εk hG).hom ▷ (((k ≫ k₂) ≫ k₃) ≫ w'))) ⊗≫
          (th₂ ≫ v₁ ≫ f₂) ◁ ηk.inv ▷ (k₂ ≫ k₃ ≫ w') ⊗≫
          (th₂ ≫ v₁) ◁ n₂.hom ▷ (k₃ ≫ w') ⊗≫ (th₂ ≫ v₁ ≫ v₂) ◁ hex₃.inv ⊗≫ 𝟙 _ := by
      rw [← eₖ]; bicategory
    _ = 𝟙 _ ⊗≫ r₀ ◁ h₂.hom ▷ z₂ ⊗≫ ((r₀ ≫ g₁) ◁ (g₂ ◁ n₁.hom) ≫
            (appendLeg εk hG).hom ▷ (g₂ ≫ w ≫ w')) ⊗≫
          (th₂ ≫ v₁ ≫ f₂ ≫ kl) ◁ conj₂.inv ▷ w' ⊗≫
          (th₂ ≫ v₁ ≫ f₂) ◁ ηk.inv ▷ (k₂ ≫ k₃ ≫ w') ⊗≫
          (th₂ ≫ v₁) ◁ n₂.hom ▷ (k₃ ≫ w') ⊗≫ (th₂ ≫ v₁ ≫ v₂) ◁ hex₃.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ r₀ ◁ (𝟙 ((r₁ ≫ bb) ≫ z₁) ⊗≫ h₂.hom) ▷ z₂ ⊗≫
          (appendLeg εk hG).hom ▷ (g₂ ≫ g₃ ≫ z₂) ⊗≫
          (th₂ ≫ v₁ ≫ f₂ ≫ kl ≫ g₂) ◁ n₁.hom ⊗≫
          (th₂ ≫ v₁ ≫ f₂ ≫ kl) ◁ conj₂.inv ▷ w' ⊗≫
          (th₂ ≫ v₁ ≫ f₂) ◁ ηk.inv ▷ (k₂ ≫ k₃ ≫ w') ⊗≫
          (th₂ ≫ v₁) ◁ n₂.hom ▷ (k₃ ≫ w') ⊗≫ (th₂ ≫ v₁ ≫ v₂) ◁ hex₃.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ r₀ ◁ (appendLeg ε₂ h₂).hom ▷ (z₁ ≫ z₂) ⊗≫
          ((r₀ ≫ g₁) ◁ ((g₂ ≫ g₃) ◁ (η₂.inv ▷ z₂)) ≫
            (appendLeg εk hG).hom ▷ ((g₂ ≫ g₃) ≫ 𝟙 Z ≫ z₂)) ⊗≫
          (th₂ ≫ v₁ ≫ f₂ ≫ kl ≫ g₂) ◁ n₁.hom ⊗≫
          (th₂ ≫ v₁ ≫ f₂ ≫ kl) ◁ conj₂.inv ▷ w' ⊗≫
          (th₂ ≫ v₁ ≫ f₂) ◁ ηk.inv ▷ (k₂ ≫ k₃ ≫ w') ⊗≫
          (th₂ ≫ v₁) ◁ n₂.hom ▷ (k₃ ≫ w') ⊗≫ (th₂ ≫ v₁ ≫ v₂) ◁ hex₃.inv ⊗≫ 𝟙 _ := by
      rw [← e₂]; bicategory
    _ = _ := by
      rw [whisker_exchange, ← hA]; bicategory

variable {oA : U' ⟶ S} {ob : S ⟶ U'} {A₀ : O ⟶ o} {e' : Q ⟶ R} {e : R ⟶ Q} {A' : O' ⟶ t₀}
  {χT : O' ⟶ U'} {χa : W' ⟶ S}

/-- A descended cell, followed by two ends, is the composite of cells that a shuffle equation
gives. -/
theorem core_closed (hth : IsEquivalence th₃) (hp₀ : IsEquivalence p₀)
    (η₁ : 𝟙 U₁ ≅ lq ≫ ql) (ε₁ : ql ≫ lq ≅ 𝟙 U') (adj₁ : Bicategory.Adjunction lq ql)
    (hu₁ : adj₁.unit = η₁.hom) (hc₁ : adj₁.counit = ε₁.hom)
    (η₂ : 𝟙 Z ≅ l₂ ≫ z₁) (ε₂ : z₁ ≫ l₂ ≅ 𝟙 S) (adj₂ : Bicategory.Adjunction l₂ z₁)
    (hu₂ : adj₂.unit = η₂.hom) (hc₂ : adj₂.counit = ε₂.hom)
    (ηk : 𝟙 A₂ ≅ kl ≫ k) (εk : k ≫ kl ≅ 𝟙 W') (adjk : Bicategory.Adjunction kl k)
    (huk : adjk.unit = ηk.hom) (hck : adjk.counit = εk.hom)
    (h₁ : p₄ ≫ bb₀ ≫ ql ≅ th₃ ≫ v₃' ≫ w₃)
    (h₂ : r₁ ≫ bb ≫ z₁ ≅ g₁ ≫ g₂ ≫ g₃) (hG : r₀ ≫ g₁ ≫ k ≅ th₂ ≫ v₁ ≫ f₂)
    (κ : th₃ ≫ χT ≅ p₄ ≫ bb₀) (o₁ : χT ≅ v₃' ≫ w₃ ≫ lq)
    (hκ : κ.inv ≫ th₃ ◁ o₁.hom = (appendLeg ε₁ h₁).hom)
    (D : g₁ ≫ χa ≅ r₁ ≫ bb) (o₂ : χa ≅ g₂ ≫ g₃ ≫ l₂)
    (hD : D.inv ≫ g₁ ◁ o₂.hom = (appendLeg ε₂ h₂).hom)
    (A : th₂ ≫ χc ≅ r₀ ≫ g₁) (spl : χc ≅ v₁ ≫ f₂ ≫ kl)
    (hA : A.inv ≫ th₂ ◁ spl.hom = (appendLeg εk hG).hom)
    (conj₁ : (v₁ ≫ v₂) ≫ v₃ ≅ P' ≫ v₃') (n₁ : g₃ ≫ z₂ ≅ w ≫ w')
    (conj₂ : (k ≫ k₂) ≫ k₃ ≅ g₂ ≫ w) (n₂ : f₂ ≫ k₂ ≅ v₂ ≫ f₂')
    (hex₃ : v₃ ≫ w₃ ≫ Q₁ ≅ f₂' ≫ k₃ ≫ w')
    (cX : (ob ≫ ql) ≫ Q₁ ≅ z₁ ≫ z₂) (bn : e ≫ bb₀ ≅ bb ≫ ob)
    (cA : (r₀ ≫ r₁) ≫ e ≅ p₀ ≫ p₄) (nb : e' ≫ bb ≅ bb₀ ≫ oA) (ηo : 𝟙 U' ≅ oA ≫ ob)
    (wR : p₄ ≫ e' ≅ A₀ ≫ r₀ ≫ r₁) (i₀ : p₀ ≫ A₀ ≅ 𝟙 o) (nT : th₃ ≫ A' ≅ A₀ ≫ th₂)
    (ni : th₂ ≫ P' ≅ p₀ ≫ th₃) (i' : A' ≫ P' ≅ 𝟙 O')
    (ω : χT ≫ oA ≅ A' ≫ χc ≫ χa)
    (hω : SquareComm (pasteNat κ nb.symm) (pasteNat nT (pasteNat A D)) wR.hom ω.hom)
    (hp : 𝟙 (p₀ ≫ p₄ ≫ bb₀ ≫ oA ≫ z₁ ≫ z₂) ⊗≫ p₀ ◁ (p₄ ◁ nb.inv) ▷ (z₁ ≫ z₂) ⊗≫
        p₀ ◁ wR.hom ▷ (bb ≫ z₁ ≫ z₂) ⊗≫ i₀.hom ▷ ((r₀ ≫ r₁) ≫ bb ≫ z₁ ≫ z₂) ⊗≫
        𝟙 ((r₀ ≫ r₁) ≫ bb ≫ z₁ ≫ z₂) =
      𝟙 (p₀ ≫ p₄ ≫ bb₀ ≫ oA ≫ z₁ ≫ z₂) ≫
        p₀ ◁ p₄ ◁ bb₀ ◁ (whiskerLeftIso oA (cX.symm ≪≫ α_ ob ql Q₁) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso ηo.symm (ql ≫ Q₁) ≪≫ λ_ _).hom ≫
        (Iso.refl _ ≪⊗≫ whiskerLeftIso ((r₀ ≫ r₁) ≫ bb) cX.symm ≪⊗≫
          whiskerRightIso (whiskerLeftIso (r₀ ≫ r₁) bn.symm) (ql ≫ Q₁) ≪⊗≫
          whiskerRightIso cA (bb₀ ≫ ql ≫ Q₁) ≪⊗≫ Iso.refl _).symm.hom)
    (hn : 𝟙 (p₀ ≫ th₃) ⊗≫ (p₀ ≫ th₃) ◁ i'.inv ⊗≫ p₀ ◁ nT.hom ▷ P' ⊗≫
        i₀.hom ▷ (th₂ ≫ P') ⊗≫ 𝟙 (th₂ ≫ P') = ni.symm.hom)
    (sh : 𝟙 (r₀ ≫ r₁ ≫ bb ≫ z₁ ≫ z₂) ⊗≫ (r₀ ≫ r₁ ≫ bb) ◁ cX.inv ⊗≫
        ((r₀ ≫ r₁) ◁ bn.inv) ▷ (ql ≫ Q₁) ⊗≫ cA.hom ▷ (bb₀ ≫ ql ≫ Q₁) ⊗≫
        (p₀ ◁ h₁.hom) ▷ Q₁ ⊗≫ ni.inv ▷ (v₃' ≫ w₃ ≫ Q₁) ⊗≫
        (th₂ ◁ conj₁.inv) ▷ (w₃ ≫ Q₁) ⊗≫ 𝟙 (th₂ ≫ v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁) =
      𝟙 (r₀ ≫ r₁ ≫ bb ≫ z₁ ≫ z₂) ⊗≫ (r₀ ◁ h₂.hom) ▷ z₂ ⊗≫ (r₀ ≫ g₁ ≫ g₂) ◁ n₁.hom ⊗≫
        ((r₀ ≫ g₁) ◁ conj₂.inv) ▷ w' ⊗≫ hG.hom ▷ (k₂ ≫ k₃ ≫ w') ⊗≫
        ((th₂ ≫ v₁) ◁ n₂.hom) ▷ (k₃ ≫ w') ⊗≫ (th₂ ≫ v₁ ≫ v₂) ◁ hex₃.inv ⊗≫
        𝟙 (th₂ ≫ v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁)) :
    ω.hom ▷ (z₁ ≫ z₂) =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso χT (whiskerLeftIso oA (cX.symm ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso ηo.symm _ ≪≫ λ_ _) ≪⊗≫
        (whiskerRightIso o₁ (ql ≫ Q₁) ≪⊗≫
          whiskerRightIso (whiskerLeftIso (v₃' ≫ w₃) η₁.symm) Q₁ ≪⊗≫
          Iso.refl ((v₃' ≫ w₃) ≫ Q₁)) ≪⊗≫
        whiskerRightIso i'.symm ((v₃' ≫ w₃) ≫ Q₁) ≪⊗≫
        whiskerLeftIso A' (whiskerRightIso conj₁.symm (w₃ ≫ Q₁)) ≪⊗≫
        whiskerLeftIso A' (whiskerRightIso spl (χa ≫ z₁ ≫ z₂) ≪≫
          whiskerLeftIso _ (whiskerRightIso o₂ _) ≪⊗≫
          whiskerLeftIso (v₁ ≫ f₂ ≫ kl ≫ g₂ ≫ g₃) (whiskerRightIso η₂.symm z₂) ≪⊗≫
          whiskerLeftIso (v₁ ≫ f₂ ≫ kl ≫ g₂) n₁ ≪⊗≫
          whiskerRightIso (whiskerLeftIso (v₁ ≫ f₂ ≫ kl) conj₂.symm) w' ≪⊗≫
          whiskerRightIso (whiskerLeftIso (v₁ ≫ f₂) ηk.symm) (k₂ ≫ k₃ ≫ w') ≪⊗≫
          whiskerRightIso (whiskerLeftIso v₁ n₂) (k₃ ≫ w') ≪⊗≫
          whiskerLeftIso (v₁ ≫ v₂) hex₃.symm ≪⊗≫
          Iso.refl (v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁)).symm ≪⊗≫
        Iso.refl ((A' ≫ χc ≫ χa) ≫ z₁ ≫ z₂)).hom := by
  refine hth.whiskerLeft_injective ?_
  let K := (pasteNat A D).symm
  let Ψ : (χc ≫ χa) ≫ z₁ ≫ z₂ ≅ v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁ :=
    α_ _ _ _ ≪≫ (whiskerRightIso spl (χa ≫ z₁ ≫ z₂) ≪≫
      whiskerLeftIso _ (whiskerRightIso o₂ _) ≪⊗≫
      whiskerLeftIso (v₁ ≫ f₂ ≫ kl ≫ g₂ ≫ g₃) (whiskerRightIso η₂.symm z₂) ≪⊗≫
      whiskerLeftIso (v₁ ≫ f₂ ≫ kl ≫ g₂) n₁ ≪⊗≫
      whiskerRightIso (whiskerLeftIso (v₁ ≫ f₂ ≫ kl) conj₂.symm) w' ≪⊗≫
      whiskerRightIso (whiskerLeftIso (v₁ ≫ f₂) ηk.symm) (k₂ ≫ k₃ ≫ w') ≪⊗≫
      whiskerRightIso (whiskerLeftIso v₁ n₂) (k₃ ≫ w') ≪⊗≫
      whiskerLeftIso (v₁ ≫ v₂) hex₃.symm ≪⊗≫
      Iso.refl (v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁))
  let J : oA ≫ z₁ ≫ z₂ ≅ ql ≫ Q₁ := whiskerLeftIso oA (cX.symm ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso ηo.symm _ ≪≫ λ_ _
  let cT : χT ≫ ql ≫ Q₁ ≅ (v₃' ≫ w₃) ≫ Q₁ :=
    whiskerRightIso o₁ (ql ≫ Q₁) ≪⊗≫
      whiskerRightIso (whiskerLeftIso (v₃' ≫ w₃) η₁.symm) Q₁ ≪⊗≫ Iso.refl _
  let cX' : P' ≫ (v₃' ≫ w₃) ≫ Q₁ ≅ v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁ :=
    Iso.refl _ ≪⊗≫ whiskerRightIso conj₁.symm (w₃ ≫ Q₁) ≪⊗≫ Iso.refl _
  let C := 𝟙 (r₀ ≫ r₁ ≫ bb ≫ z₁ ≫ z₂) ⊗≫ (r₀ ≫ r₁ ≫ bb) ◁ cX.inv ⊗≫
    ((r₀ ≫ r₁) ◁ bn.inv) ▷ (ql ≫ Q₁) ⊗≫ cA.hom ▷ (bb₀ ≫ ql ≫ Q₁) ⊗≫
      𝟙 (p₀ ≫ p₄ ≫ bb₀ ≫ ql ≫ Q₁)
  have hsh := core_shuffle (C := C) η₁ ε₁ adj₁ hu₁ hc₁ η₂ ε₂ adj₂ hu₂ hc₂ ηk εk adjk huk hck h₁
    ni.symm conj₁ h₂ hG A.symm spl hA n₁ conj₂ n₂ hex₃ <| by
      calc
        _ = 𝟙 (r₀ ≫ r₁ ≫ bb ≫ z₁ ≫ z₂) ⊗≫ (r₀ ≫ r₁ ≫ bb) ◁ cX.inv ⊗≫
              ((r₀ ≫ r₁) ◁ bn.inv) ▷ (ql ≫ Q₁) ⊗≫ cA.hom ▷ (bb₀ ≫ ql ≫ Q₁) ⊗≫
              (p₀ ◁ h₁.hom) ▷ Q₁ ⊗≫ ni.inv ▷ (v₃' ≫ w₃ ≫ Q₁) ⊗≫
              (th₂ ◁ conj₁.inv) ▷ (w₃ ≫ Q₁) ⊗≫
              𝟙 (th₂ ≫ v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁) := by
          simp only [C, Iso.symm_hom]; bicategory
        _ = _ := by rw [sh]; bicategory
  have hc := core_omega κ nb wR nT K J cT i'.symm cX' Ψ i₀
    (Iso.refl _ ≪⊗≫ whiskerLeftIso ((r₀ ≫ r₁) ≫ bb) cX.symm ≪⊗≫
      whiskerRightIso (whiskerLeftIso (r₀ ≫ r₁) bn.symm) (ql ≫ Q₁) ≪⊗≫
      whiskerRightIso cA (bb₀ ≫ ql ≫ Q₁) ≪⊗≫ Iso.refl _).symm ni.symm hp₀ (by
      calc
        _ = _ := by bicategory
        _ = _ := hp
        _ = _ := rfl) (by
      simp only [K, Ψ, cT, cX', C, pasteNat, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
        Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
        whiskerRightIso_hom, whiskerRightIso_inv] at hsh ⊢
      calc
        _ = 𝟙 ((r₀ ≫ r₁) ≫ bb ≫ z₁ ≫ z₂) ⊗≫ (C ⊗≫
              p₀ ◁ (κ.inv ≫ th₃ ◁ o₁.hom) ▷ (ql ≫ Q₁) ⊗≫
              (p₀ ≫ th₃) ◁ (v₃' ≫ w₃) ◁ η₁.inv ▷ Q₁ ⊗≫ ni.inv ▷ ((v₃' ≫ w₃) ≫ Q₁) ⊗≫
              th₂ ◁ conj₁.inv ▷ (w₃ ≫ Q₁) ⊗≫ 𝟙 (th₂ ≫ v₁ ≫ v₂ ≫ v₃ ≫ w₃ ≫ Q₁)) := by
          simp only [C]; bicategory
        _ = 𝟙 _ ⊗≫ r₀ ◁ (D.inv ≫ g₁ ◁ o₂.hom) ▷ (z₁ ≫ z₂) ⊗≫
              (A.inv ≫ th₂ ◁ spl.hom) ▷ ((g₂ ≫ g₃ ≫ l₂) ≫ z₁ ≫ z₂) ⊗≫
              (th₂ ≫ v₁ ≫ f₂ ≫ kl ≫ g₂ ≫ g₃) ◁ η₂.inv ▷ z₂ ⊗≫
              (th₂ ≫ v₁ ≫ f₂ ≫ kl ≫ g₂) ◁ n₁.hom ⊗≫
              (th₂ ≫ v₁ ≫ f₂ ≫ kl) ◁ conj₂.inv ▷ w' ⊗≫
              (th₂ ≫ v₁ ≫ f₂) ◁ ηk.inv ▷ (k₂ ≫ k₃ ≫ w') ⊗≫
              (th₂ ≫ v₁) ◁ n₂.hom ▷ (k₃ ≫ w') ⊗≫ (th₂ ≫ v₁ ≫ v₂) ◁ hex₃.inv ⊗≫ 𝟙 _ := by
          rw [hκ, hD]; simp only [C]; rw [hsh]; bicategory
        _ = 𝟙 _ ⊗≫ r₀ ◁ D.inv ▷ (z₁ ≫ z₂) ⊗≫ ((r₀ ≫ g₁) ◁ o₂.hom ▷ (z₁ ≫ z₂) ≫
              (A.inv ≫ th₂ ◁ spl.hom) ▷ ((g₂ ≫ g₃ ≫ l₂) ≫ z₁ ≫ z₂)) ⊗≫
              (th₂ ≫ v₁ ≫ f₂ ≫ kl ≫ g₂ ≫ g₃) ◁ η₂.inv ▷ z₂ ⊗≫
              (th₂ ≫ v₁ ≫ f₂ ≫ kl ≫ g₂) ◁ n₁.hom ⊗≫
              (th₂ ≫ v₁ ≫ f₂ ≫ kl) ◁ conj₂.inv ▷ w' ⊗≫
              (th₂ ≫ v₁ ≫ f₂) ◁ ηk.inv ▷ (k₂ ≫ k₃ ≫ w') ⊗≫
              (th₂ ≫ v₁) ◁ n₂.hom ▷ (k₃ ≫ w') ⊗≫ (th₂ ≫ v₁ ≫ v₂) ◁ hex₃.inv ⊗≫ 𝟙 _ := by
          bicategory
        _ = _ := by rw [whisker_exchange]; bicategory) hn
  have hω' : th₃ ◁ ω.hom = 𝟙 _ ⊗≫ κ.hom ▷ oA ⊗≫ p₄ ◁ nb.inv ⊗≫
      wR.hom ▷ bb ⊗≫ A₀ ◁ K.hom ⊗≫ nT.inv ▷ (χc ≫ χa) ⊗≫
        𝟙 (th₃ ≫ A' ≫ χc ≫ χa) := by
    have h : th₃ ◁ ω.hom = (pasteNat κ nb.symm).hom ≫ wR.hom ▷ bb ≫
        (pasteNat nT (pasteNat A D)).inv :=
      ((Iso.eq_comp_inv _).2 hω).trans (Category.assoc _ _ _)
    rw [h]
    simp only [K, pasteNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
    bicategory
  calc
    _ = 𝟙 _ ⊗≫ (th₃ ◁ ω.hom) ▷ (z₁ ≫ z₂) ⊗≫
          𝟙 (th₃ ≫ (A' ≫ χc ≫ χa) ≫ z₁ ≫ z₂) := by bicategory
    _ = _ := by
      rw [hω', hc]
      simp only [J, cT, cX', Ψ, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
        Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
        whiskerRightIso_hom, whiskerRightIso_inv]
      bicategory

end Shuffle

end FarTopology.Fusion
