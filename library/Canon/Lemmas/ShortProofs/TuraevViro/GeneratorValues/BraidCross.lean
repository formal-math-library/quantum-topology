/-
Two neighbouring branches of a plane tree and the braiding of the Drinfeld centre.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorValue

/-!
# The braiding on the values of plane trees

The edges `P` and `Q` run to the same branch `b`, one on either side of a neighbouring branch `S`,
and cut the plane tree into a 2-cell `P b Q' W` and a 2-cell `P' S Q`.  Merged along `Q` the
branches stand in the order `b`, `S`, `W`, merged along `P` in the order `S`, `b`, `W`, and the
values differ by the half-braiding of `b` with `S`.

## Main results

* `crossPair_braid`: the two values.
* `mates_comp`: mates followed by a morphism on the common leg.
* `branches_braid`: the two values, with the neighbouring branch inside an edge.
-/

universe v u

noncomputable section

open CategoryTheory MonoidalCategory StringNet

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The branch across its neighbour.** For mates `n` and `θ` of the vertex of the 2-cell behind
the neighbour, carrying `b` across the one edge is carrying it across the other and then across
the neighbour. -/
theorem crossPair_braid (b : Center C) {P P' Q Q' S : C} (eP : P ⊗ P' ⟶ 𝟙_ C)
    (eQ : Q ⊗ Q' ⟶ 𝟙_ C) (n : P ⟶ S ⊗ Q) (θ : Q' ⟶ P' ⊗ S)
    (hc : n ▷ Q' ≫ (α_ S Q Q').hom ≫ S ◁ eQ ≫ (ρ_ S).hom =
      P ◁ θ ≫ (α_ P P' S).inv ≫ eP ▷ S ≫ (λ_ S).hom) (W : C) :
    P ◁ b.1 ◁ (θ ▷ W ≫ (α_ P' S W).hom) ≫ crossPair b eP (S ⊗ W) ≫ (α_ b.1 S W).inv ≫
        (b.2.β S).hom ▷ W ≫ (α_ S b.1 W).hom =
      n ▷ (b.1 ⊗ (Q' ⊗ W)) ≫ (α_ S Q _).hom ≫ S ◁ crossPair b eQ W := by
  calc
    _ = 𝟙 _ ⊗≫ ((P ⊗ b.1) ◁ θ ≫ (b.2.β P).inv ▷ (P' ⊗ S)) ▷ W ⊗≫
          b.1 ◁ eP ▷ S ▷ W ⊗≫ (b.2.β S).hom ▷ W ⊗≫ 𝟙 _ := by
      dsimp only [crossPair]
      monoidal
    _ = 𝟙 _ ⊗≫ (b.2.β P).inv ▷ Q' ▷ W ⊗≫
          b.1 ◁ (P ◁ θ ≫ (α_ P P' S).inv ≫ eP ▷ S ≫ (λ_ S).hom) ▷ W ⊗≫
          (b.2.β S).hom ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ ((b.2.β P).inv ≫ b.1 ◁ n) ▷ Q' ▷ W ⊗≫ b.1 ◁ S ◁ eQ ▷ W ⊗≫
          (b.2.β S).hom ▷ W ⊗≫ 𝟙 _ := by
      rw [← hc]
      monoidal
    _ = 𝟙 _ ⊗≫ (n ▷ b.1 ≫ (b.2.β (S ⊗ Q)).inv) ▷ Q' ▷ W ⊗≫ b.1 ◁ S ◁ eQ ▷ W ⊗≫
          (b.2.β S).hom ▷ W ⊗≫ 𝟙 _ := by
      rw [← whiskerRight_halfBraiding_inv]
    _ = 𝟙 _ ⊗≫ n ▷ (b.1 ⊗ (Q' ⊗ W)) ⊗≫ S ◁ (b.2.β Q).inv ▷ (Q' ⊗ W) ⊗≫
          ((b.2.β S).inv ▷ (Q ⊗ Q') ≫ (b.1 ⊗ S) ◁ eQ) ▷ W ⊗≫
          (b.2.β S).hom ▷ W ⊗≫ 𝟙 _ := by
      rw [halfBraiding_tensor_inv']
      monoidal
    _ = 𝟙 _ ⊗≫ n ▷ (b.1 ⊗ (Q' ⊗ W)) ⊗≫ S ◁ (b.2.β Q).inv ▷ (Q' ⊗ W) ⊗≫
          (S ⊗ b.1) ◁ eQ ▷ W ⊗≫ ((b.2.β S).inv ≫ (b.2.β S).hom) ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [Iso.inv_hom_id]
      dsimp only [crossPair]
      monoidal

/-- Mates stay mates when a morphism follows them on the common leg. -/
theorem mates_comp {P P' Q Q' S S' : C} (eP : P ⊗ P' ⟶ 𝟙_ C) (eQ : Q ⊗ Q' ⟶ 𝟙_ C)
    (n : P ⟶ S ⊗ Q) (θ : Q' ⟶ P' ⊗ S)
    (hc : n ▷ Q' ≫ (α_ S Q Q').hom ≫ S ◁ eQ ≫ (ρ_ S).hom =
      P ◁ θ ≫ (α_ P P' S).inv ≫ eP ▷ S ≫ (λ_ S).hom) (κ : S ⟶ S') :
    (n ≫ κ ▷ Q) ▷ Q' ≫ (α_ S' Q Q').hom ≫ S' ◁ eQ ≫ (ρ_ S').hom =
      P ◁ (θ ≫ P' ◁ κ) ≫ (α_ P P' S').inv ≫ eP ▷ S' ≫ (λ_ S').hom := by
  calc
    _ = 𝟙 _ ⊗≫ n ▷ Q' ⊗≫ (κ ▷ (Q ⊗ Q') ≫ S' ◁ eQ) ⊗≫ 𝟙 _ := by monoidal
    _ = (n ▷ Q' ≫ (α_ S Q Q').hom ≫ S ◁ eQ ≫ (ρ_ S).hom) ≫ κ := by
      rw [← whisker_exchange]
      monoidal
    _ = (P ◁ θ ≫ (α_ P P' S).inv ≫ eP ▷ S ≫ (λ_ S).hom) ≫ κ := by rw [hc]
    _ = 𝟙 _ ⊗≫ P ◁ θ ⊗≫ (eP ▷ S ≫ 𝟙_ C ◁ κ) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

private theorem crossPair_split (c : Center C) {U U' X Y G : C} (e : U ⊗ U' ⟶ 𝟙_ C)
    (f : X ⟶ c.1) (g : Y ⟶ G) :
    (α_ U (X ⊗ U') Y).hom ≫ U ◁ (α_ X U' Y).hom ≫ U ◁ (f ⊗ₘ U' ◁ g) ≫ crossPair c e G =
      (U ◁ (f ⊗ₘ (ρ_ U').inv) ≫ crossPair c e (𝟙_ C) ≫ (ρ_ c.1).hom) ⊗ₘ g := by
  dsimp only [crossPair]
  simp only [tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ U ◁ f ▷ U' ▷ Y ⊗≫
          ((U ⊗ c.1) ◁ (U' ◁ g) ≫ (c.2.β U).inv ▷ (U' ⊗ G)) ⊗≫ c.1 ◁ e ▷ G ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ U ◁ f ▷ U' ▷ Y ⊗≫ (c.2.β U).inv ▷ (U' ⊗ Y) ⊗≫
          c.1 ◁ ((U ⊗ U') ◁ g ≫ e ▷ G) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

/-- **Two neighbouring branches.** The values `fb` and `fc` of the two branches and `fa` of what
follows them, with the branch `c` inside the edge `U`: merged along either of the edges to `b`,
they differ by the half-braiding of `b` with `c`. -/
theorem branches_braid (b c : Center C) {P P' Q Q' U U' Xb Xc Xa W : C}
    (eP : P ⊗ P' ⟶ 𝟙_ C) (eQ : Q ⊗ Q' ⟶ 𝟙_ C) (eU : U ⊗ U' ⟶ 𝟙_ C)
    (n : P ⟶ (U ⊗ (Xc ⊗ U')) ⊗ Q) (θ : Q' ⟶ P' ⊗ (U ⊗ (Xc ⊗ U')))
    (hc : n ▷ Q' ≫ (α_ _ Q Q').hom ≫ _ ◁ eQ ≫ (ρ_ _).hom =
      P ◁ θ ≫ (α_ P P' _).inv ≫ eP ▷ _ ≫ (λ_ _).hom)
    (fb : Xb ⟶ b.1) (fc : Xc ⟶ c.1) (fa : Xa ⟶ W) :
    P ◁ Xb ◁ (θ ▷ Xa ≫ (α_ P' _ Xa).hom ≫
          P' ◁ ((α_ U _ Xa).hom ≫ U ◁ (α_ Xc U' Xa).hom)) ≫
        P ◁ (fb ⊗ₘ P' ◁ (U ◁ (fc ⊗ₘ U' ◁ fa) ≫ crossPair c eU W)) ≫
        crossPair b eP (c.1 ⊗ W) ≫ (α_ b.1 c.1 W).inv ≫ (b.2.β c.1).hom ▷ W ≫
        (α_ c.1 b.1 W).hom =
      n ▷ (Xb ⊗ (Q' ⊗ Xa)) ≫ (α_ _ Q _).hom ≫ (α_ U _ _).hom ≫ U ◁ (α_ Xc U' _).hom ≫
        U ◁ (fc ⊗ₘ U' ◁ (Q ◁ (fb ⊗ₘ Q' ◁ fa) ≫ crossPair b eQ W)) ≫
        crossPair c eU (b.1 ⊗ W) := by
  set κ := U ◁ (fc ⊗ₘ (ρ_ U').inv) ≫ crossPair c eU (𝟙_ C) ≫ (ρ_ c.1).hom
  have key := crossPair_braid b eP eQ (n ≫ κ ▷ Q) (θ ≫ P' ◁ κ) (mates_comp eP eQ n θ hc κ) W
  have hL : P ◁ Xb ◁ (θ ▷ Xa ≫ (α_ P' _ Xa).hom ≫
          P' ◁ ((α_ U _ Xa).hom ≫ U ◁ (α_ Xc U' Xa).hom)) ≫
        P ◁ (fb ⊗ₘ P' ◁ (U ◁ (fc ⊗ₘ U' ◁ fa) ≫ crossPair c eU W)) =
      P ◁ (fb ⊗ₘ Q' ◁ fa) ≫ P ◁ b.1 ◁ ((θ ≫ P' ◁ κ) ▷ W ≫ (α_ P' c.1 W).hom) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    refine congrArg (P ◁ ·) ?_
    rw [← id_tensorHom Xb, tensorHom_comp_tensorHom, Category.id_comp, ← id_tensorHom b.1,
      tensorHom_comp_tensorHom, Category.comp_id]
    refine congrArg (fb ⊗ₘ ·) ?_
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    rw [crossPair_split c eU fc fa, tensorHom_def κ fa]
    calc
      _ = 𝟙 _ ⊗≫ (θ ▷ Xa ≫ _ ◁ (𝟙 Xa)) ⊗≫ P' ◁ κ ▷ Xa ⊗≫ P' ◁ c.1 ◁ fa ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((θ ≫ P' ◁ κ) ▷ Xa ≫ (P' ⊗ c.1) ◁ fa) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        rw [← whisker_exchange]
        monoidal
  have hR : n ▷ (Xb ⊗ (Q' ⊗ Xa)) ≫ (α_ _ Q _).hom ≫ (α_ U _ _).hom ≫ U ◁ (α_ Xc U' _).hom ≫
        U ◁ (fc ⊗ₘ U' ◁ (Q ◁ (fb ⊗ₘ Q' ◁ fa) ≫ crossPair b eQ W)) ≫
        crossPair c eU (b.1 ⊗ W) =
      P ◁ (fb ⊗ₘ Q' ◁ fa) ≫ (n ≫ κ ▷ Q) ▷ (b.1 ⊗ (Q' ⊗ W)) ≫ (α_ c.1 Q _).hom ≫
        c.1 ◁ crossPair b eQ W := by
    rw [crossPair_split c eU fc, tensorHom_def κ, tensorHom_def fb]
    calc
      _ = 𝟙 _ ⊗≫ ((n ≫ κ ▷ Q) ▷ (Xb ⊗ (Q' ⊗ Xa)) ≫ (c.1 ⊗ Q) ◁ (fb ▷ (Q' ⊗ Xa) ≫ b.1 ◁ Q' ◁ fa)) ⊗≫
            c.1 ◁ crossPair b eQ W ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [← whisker_exchange]
        monoidal
  rw [hR, ← key, reassoc_of% hL]

end ShortProofs.TuraevViroExtended
