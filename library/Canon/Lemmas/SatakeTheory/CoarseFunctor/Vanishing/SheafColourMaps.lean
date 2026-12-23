import Canon.Lemmas.CategoryTheory.FiberedCategory.ExplicitLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafColours

/-!
# Maps of sheaves as maps of colours

Let sheaves on some spaces be read as colours.  Arrows from a colour to that of a sheaf are maps of
sheaves, if they factor through a cocartesian arrow to the colour of another sheaf.

## Main results

* `CategoryTheory.TensorPullback.pullExterior_eq_comp`: the pullback of an arrow from an exterior
  product, step by step.
* `SatakeTheory.SheafColours.existsUnique_comp_map`: maps of sheaves as arrows of colours.
* `SatakeTheory.SheafColours.restrict_id`: the identity of the labels does not change the colours.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Opposite MonoidalCategory LanglandsStatement TensorPullback

noncomputable section

namespace CategoryTheory.TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {V V' A A' B B' : S} {t : V ⟶ A} {t' : V' ⟶ A'} {s : V ⟶ V'} {t₁ : V ⟶ B} {t₁' : V' ⟶ B'}

/-- The pullback of an arrow from an exterior product, step by step. -/
theorem pullExterior_eq_comp {r : A ⟶ A'} {r₁ : B ⟶ B'} (ht : s ≫ t' = t ≫ r)
    (ht₁ : s ≫ t₁' = t₁ ≫ r₁) {a : 𝒜 A} {a' : 𝒜 A'} {b : 𝒜 B} {b' : 𝒜 B'}
    (f : a ⟶ (F.map r).obj a') (f₁ : b ⟶ (F.map r₁).obj b') {z : 𝒜 V} {z' : 𝒜 V'}
    (θ : (F.map t').obj a' ⊗ (F.map t₁').obj b' ⟶ z') (g : (F.map s).obj z' ⟶ z) :
    pullExterior ht ht₁ f f₁ θ g = ((F.map t).map f ⊗ₘ (F.map t₁).map f₁) ≫
      ((squareArrow ht (𝟙 _) ⊗ₘ squareArrow ht₁ (𝟙 _)) ≫
        Functor.LaxMonoidal.μ (F.map s) _ _) ≫ (F.map s).map θ ≫ g := by
  simp [pullExterior, squareArrow, tensorHom_comp_tensorHom_assoc]

/-- Squares over the image of an identity and over the identity. -/
theorem squareArrow_idIso_along {T : Type*} [Category* T] (G : T ⥤ S) {A : T} {t : V ⟶ G.obj A}
    {t' : V' ⟶ G.obj A} (e : s ≫ t' = t ≫ G.map (𝟙 A)) (e' : s ≫ t' = t ≫ 𝟙 _)
    (c : 𝒜 (G.obj A)) :
    squareArrow (F := F) e ((F.along G).idIso c).hom = squareArrow e' (F.idIso c).hom := by
  have key {r : G.obj A ⟶ G.obj A} (hr : r = 𝟙 _) {j : c ⟶ (F.map r).obj c} {w : r ≫ r = r}
      (hj : (F.map r).map j = (F.comp w).inv.app c) (e : s ≫ t' = t ≫ r) :
      squareArrow e j = squareArrow e' (F.idIso c).hom := by
    subst hr
    obtain rfl := (F.map (𝟙 _)).map_injective (hj.trans (F.map_idIso_id c).symm)
    rfl
  exact key (G.map_id A) ((F.along G).map_idIso_id c) e

/-- Squares over a map that is the identity. -/
theorem squareArrow_comp_inv {r : A ⟶ A} (hr : r = 𝟙 A) {z : A ⟶ B} (w : r ≫ z = z) {t' : V' ⟶ A}
    (e : s ≫ t' = t ≫ r) (e' : s ≫ t' = t ≫ 𝟙 A) (c : 𝒜 B) : squareArrow e ((F.comp w).inv.app c) =
      squareArrow e' ((F.comp (Category.id_comp z)).inv.app c) := by
  subst hr
  rfl

end CategoryTheory.TensorPullback

namespace SatakeTheory.SheafColours

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {S : Type u₁}
  [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{w} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second) {Q : NewLabels.{w} 0} {A B : 𝒜 (Y.obj (op Q))}

theorem obj_colour (A : 𝒜 (Y.obj (op Q))) :
    P.obj ((K.colour Q).obj A) = NewLabels.colour.obj Q :=
  have := K.isHomLift_map (𝟙 A)
  IsHomLift.domain_eq P (𝟙 (NewLabels.colour.obj Q)) ((K.colour Q).map (𝟙 A))

theorem map_injective {g g' : A ⟶ B} (h : (K.colour Q).map g = (K.colour Q).map g') : g = g' :=
  (K.existsUnique (K.isHomLift_map g')).unique h rfl

section

variable {X : FactorisationOperad.{w}} {f : X ⟶ NewLabels.colour.obj Q} {T : 𝒳}
  {ψ : T ⟶ (K.colour Q).obj A} (hψ : P.IsStronglyCocartesian f ψ)

include hψ

/-- **Maps of sheaves** are the arrows of colours over a cocartesian arrow. -/
theorem existsUnique_comp_map {τ : T ⟶ (K.colour Q).obj B} (hτ : P.IsHomLift f τ) :
    ∃! g : A ⟶ B, ψ ≫ (K.colour Q).map g = τ := by
  obtain ⟨χ, ⟨h₁, h₂⟩, h₃⟩ := hψ.existsUnique_comp (Category.comp_id f) hτ
  obtain ⟨g, hg, -⟩ := K.existsUnique h₁
  exact ⟨g, (congrArg (ψ ≫ ·) hg).trans h₂, fun g' h =>
    K.map_injective ((h₃ _ ⟨K.isHomLift_map g', h⟩).trans hg.symm)⟩

theorem hom_ext {g g' : A ⟶ B} (h : ψ ≫ (K.colour Q).map g = ψ ≫ (K.colour Q).map g') : g = g' :=
  (K.existsUnique_comp_map hψ (hψ.toIsHomLift.comp_right_id (K.isHomLift_map g'))).unique h rfl

end

/-- **The identity of the labels** does not change the colours. -/
theorem restrict_id (A : 𝒜 (Y.obj (op Q))) :
    (K.restrict (𝟙 Q)).app A = (K.colour Q).map ((F.along Y).idIso A).hom := by
  have h := K.isStronglyCocartesian_restrict (𝟙 Q) A
  have h' : P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) ((K.restrict (𝟙 Q)).app A) :=
    NewLabels.colour.map_id Q ▸ h.toIsHomLift
  obtain ⟨j, hj, -⟩ := K.existsUnique h'
  have key {s : Q ⟶ Q} (e : 𝟙 Q ≫ 𝟙 Q = s) (w : Y.map (𝟙 Q).op ≫ Y.map (𝟙 Q).op = Y.map s.op) :
      (K.restrict (𝟙 Q)).app A ≫ (K.restrict (𝟙 Q)).app _ ≫
        (K.colour Q).map ((F.comp w).hom.app A) = (K.restrict s).app A := by
    subst e
    exact K.restrict_comp _ _ _
  have w : Y.map (𝟙 Q).op ≫ Y.map (𝟙 Q).op = Y.map (𝟙 Q).op :=
    (Y.map_comp _ _).symm.trans (congrArg Y.map (Category.comp_id _))
  have hn := (K.restrict (𝟙 Q)).naturality j
  rw [hj] at hn
  have h₁ : (F.map (Y.map (𝟙 Q).op)).map j ≫ (F.comp w).hom.app A = 𝟙 _ := by
    refine K.hom_ext h ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans
      ((Category.assoc _ _ _).trans (key (Category.comp_id _) w)))
  have h₂ : j = ((F.along Y).idIso A).hom :=
    ((F.along Y).map (𝟙 (op Q))).map_injective (((cancel_mono ((F.comp w).hom.app A)).1
      (h₁.trans ((F.comp w).inv_hom_id_app A).symm)).trans ((F.along Y).map_idIso_id A).symm)
  exact hj.symm.trans (congrArg _ h₂)

end SatakeTheory.SheafColours

end
