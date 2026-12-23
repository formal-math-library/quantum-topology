/-
Images of strings over strings.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.ImageMap

/-!
# Images of strings over strings

Let the cells of a trifunctor lie over a string of arrows in its target. Then the image of the
string in its source lies over this string.

* `StatementNotions.AlgebraicTrifunctor.Comparison.imageOver`
-/

universe w v u x w' v' u' x'

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.AlgebraicTrifunctor

open SegalTricategory

section Squares

variable {B : Type u} [Bicategory.{w, v} B] {a b c d z : B} {u i : a ⟶ a} {χ : a ⟶ b} {t : b ⟶ b}
  {m : b ⟶ c} {r : c ⟶ c} {k : c ⟶ z} {p : a ⟶ d} {j : d ⟶ z} {x : a ⟶ z}

/-- A square whose vertical sides are isomorphic to identities. -/
theorem eq_of_comp_id {e : u ≅ 𝟙 a} {e' : t ≅ 𝟙 b} {X : u ≫ χ ≅ χ ≫ t}
    (h : X.hom ≫ χ ◁ e'.hom = e.hom ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv) :
    X.hom = e.hom ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv ≫ χ ◁ e'.inv := by
  rw [← cancel_mono (χ ◁ e'.hom), h]
  simp

/-- Squares with identities, up to isomorphism, and the comparison of two composites. -/
theorem endSquare_comm {e : u ≅ 𝟙 a} {e₁ : i ≅ 𝟙 a} {e₂ : t ≅ 𝟙 b} {e₃ : r ≅ 𝟙 c}
    {X : u ≫ χ ≅ χ ≫ t} (hX : X.hom ≫ χ ◁ e₂.hom = e.hom ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv)
    {Y : t ≫ m ≅ m ≫ r} (hY : Y.hom ≫ m ◁ e₃.hom = e₂.hom ▷ m ≫ (λ_ m).hom ≫ (ρ_ m).inv)
    {V : u ≫ p ≅ i ≫ p} (hV : V.hom ≫ e₁.hom ▷ p = e.hom ▷ p) (n : χ ≫ m ≫ k ≅ p ≫ j) :
    u ◁ n.hom ≫ (pasteNat V (n.symm ≪≫ (α_ χ m k).symm)).hom =
      (pasteNat X (pasteNat Y (whiskerRightIso e₃ k))).hom ≫ ((α_ χ m (𝟙 c)).symm ≪≫
        (ρ_ (χ ≫ m) ≪≫ (λ_ (χ ≫ m)).symm ≪≫ whiskerRightIso e₁.symm (χ ≫ m))).hom ▷ k := by
  have hV' : V.hom = e.hom ▷ p ≫ e₁.inv ▷ p := by
    rw [← hV, Category.assoc, hom_inv_whiskerRight, Category.comp_id]
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    eq_of_comp_id hX, eq_of_comp_id hY, hV']
  calc
    _ = 𝟙 _ ⊗≫ (u ◁ n.hom ≫ e.hom ▷ (p ≫ j)) ⊗≫ (e₁.inv ▷ (p ≫ j) ≫ i ◁ n.inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.hom ▷ (χ ≫ m ≫ k) ⊗≫ (n.hom ≫ n.inv) ⊗≫ e₁.inv ▷ (χ ≫ m ≫ k) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange e₁.inv n.inv]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ▷ (χ ≫ m ≫ k) ⊗≫ χ ◁ (e₂.inv ≫ e₂.hom) ▷ (m ≫ k) ⊗≫
          χ ◁ m ◁ (e₃.inv ≫ e₃.hom) ▷ k ⊗≫ e₁.inv ▷ (χ ≫ m ≫ k) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

/-- Squares with identities, up to isomorphism, and the comparison of a composite. -/
theorem endUnit_comm {e : u ≅ 𝟙 a} {e₂ : t ≅ 𝟙 b} {e₃ : r ≅ 𝟙 c} {X : u ≫ χ ≅ χ ≫ t}
    (hX : X.hom ≫ χ ◁ e₂.hom = e.hom ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv) {Y : t ≫ m ≅ m ≫ r}
    (hY : Y.hom ≫ m ◁ e₃.hom = e₂.hom ▷ m ≫ (λ_ m).hom ≫ (ρ_ m).inv) (n : χ ≫ m ≫ k ≅ x) :
    u ◁ n.hom ≫ ((whiskerRightIso e x ≪≫ λ_ x) ≪≫ n.symm ≪≫ (α_ χ m k).symm).hom =
      (pasteNat X (pasteNat Y (whiskerRightIso e₃ k))).hom ≫
        ((α_ χ m (𝟙 c)).symm ≪≫ ρ_ (χ ≫ m)).hom ▷ k := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    eq_of_comp_id hX, eq_of_comp_id hY]
  calc
    _ = 𝟙 _ ⊗≫ (u ◁ n.hom ≫ e.hom ▷ x) ⊗≫ n.inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.hom ▷ (χ ≫ m ≫ k) ⊗≫ (n.hom ≫ n.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ▷ (χ ≫ m ≫ k) ⊗≫ χ ◁ (e₂.inv ≫ e₂.hom) ▷ (m ≫ k) ⊗≫
          χ ◁ m ◁ (e₃.inv ≫ e₃.hom) ▷ k ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

end Squares

/-- The image of a square with identities, up to isomorphism. -/
theorem mapSquare_end {A C : Type*} [Bicategory A] [Bicategory C] (F : A ⥤ᵖ C) {a b : A} {i : a ⟶ a}
    {e : i ≅ 𝟙 a} {m : a ⟶ b} {X : i ≫ m ≅ m ≫ 𝟙 b}
    (hX : X.hom = e.hom ▷ m ≫ (λ_ m).hom ≫ (ρ_ m).inv) :
    (F.mapSquare X).hom ≫ F.map m ◁ (F.mapId b).hom =
      (F.map₂Iso e ≪≫ F.mapId a).hom ▷ F.map m ≫ (λ_ (F.map m)).hom ≫ (ρ_ (F.map m)).inv := by
  have h : F.map₂ (ρ_ m).inv ≫ (F.mapComp m (𝟙 b)).hom ≫ F.map m ◁ (F.mapId b).hom =
      (ρ_ (F.map m)).inv := by
    rw [← cancel_epi (F.map₂ (ρ_ m).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
      F.map₂_right_unitor]
    simp
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, hX,
    PrelaxFunctor.map₂_comp, Category.assoc, h]
  simp

/-- The image of a product of whiskered 2-cells. -/
theorem compNat_whiskerRight {Obj : Type*} {Hom : Obj → Obj → Type*} [∀ a b, Bicategory (Hom a b)]
    (comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c) {a b c : Obj} {f f₁ f₂ : Hom a b}
    {g g₁ g₂ : Hom b c} {x x' : f ⟶ f₁} {y y' : g ⟶ g₁} (e : x ≅ x') (e' : y ≅ y') (p : f₁ ⟶ f₂)
    (q : g₁ ⟶ g₂) : (compNat comp (whiskerRightIso e p) (whiskerRightIso e' q)).hom =
      ((comp a b c).map₂Iso (Iso.prod e e')).hom ▷ compHom comp p q := by
  have h := (comp a b c).map₂_whisker_right (f := x ×ₘ y) (g := x' ×ₘ y') (Iso.prod e e').hom
    (p ×ₘ q)
  exact (congrArg (fun t => ((comp a b c).mapComp (x ×ₘ y) (p ×ₘ q)).inv ≫ t ≫
    ((comp a b c).mapComp (x' ×ₘ y') (p ×ₘ q)).hom) h).trans (by simp)

/-- The comparison of the image of an identity with itself, from its square. -/
theorem unitIso_unitTri {T : AlgebraicTricategory.{w, v, u, x}} {a : T.Obj} {i i' : T.Hom a a}
    {ι : idObj T.id a ⟶ i} {ι' : idObj T.id a ⟶ i'} {p : i ⟶ i'} (e : ι ≫ p ≅ ι') :
    unitIso (unitTri ι' ≪≫ e.symm) = e := by
  ext
  simp [unitIso]

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} {G : AlgebraicTrifunctor S T obj} {n : ℕ} {v : Fin (n + 1) → S.Obj}
  {σ : ArrowString S.associator S.leftUnitor S.rightUnitor v}
  {τ : ArrowString T.associator T.leftUnitor T.rightUnitor fun i => obj (v i)}
  (c : Comparison G.comp G.unit σ τ)

/-- The map from the image of a string. -/
def Comparison.endMap : (G.imageComparison σ).Map c where
  source := (ArrowString.Over.refl σ).toMap
  target ij := c.app ij
  comp ij jk := (α_ _ _ _ ≪≫ c.χ ij jk).symm
  unit i := unitTri (τ.ι i) ≪≫ (α_ _ _ _ ≪≫ c.ι i).symm
  app ij := whiskerRightIso ((G.hom _ _).mapId _) (c.app ij)
  χ_comm {i j k} ij jk := by
    refine endSquare_comm (e := (T.comp _ _ _).map₂Iso (Iso.prod ((G.hom _ _).mapId _)
      ((G.hom _ _).mapId _)) ≪≫ (T.comp _ _ _).mapId _) (e₁ := compIdIso T.comp _ _)
      (e₂ := (G.hom _ _).map₂Iso (compIdIso S.comp _ _) ≪≫ (G.hom _ _).mapId _)
      (e₃ := (G.hom _ _).mapId _) ((G.χ _ _ _).hom.naturality_id _)
      (mapSquare_end _ (Category.assoc _ _ _)) ?_ _
    refine (congrArg (· ≫ _) (compNat_whiskerRight T.comp _ _ _ _)).trans ?_
    exact (comp_whiskerRight _ _ _).symm
  ι_comm i := by
    refine endUnit_comm (e := (T.id _).mapId pt) (e₂ := (G.hom _ _).map₂Iso ((S.id _).mapId pt) ≪≫
      (G.hom _ _).mapId _) (e₃ := (G.hom _ _).mapId _) ((G.ι _).hom.naturality_id _)
      (mapSquare_end _ (Category.assoc _ _ _)) _

theorem Comparison.unitIso_endMap (i : Fin (n + 1)) :
    unitIso (c.endMap.unit i) = α_ _ _ _ ≪≫ c.ι i :=
  unitIso_unitTri _

variable {c} in
/-- **The image of a string lies over every string over which the cells of the trifunctor lie.** -/
def Comparison.imageOver (hω : c.AssocOver @G.ω) (hγ : c.LeftOver @G.γ) (hδ : c.RightOver @G.δ) :
    (G.imageString σ).Over τ where
  app ij := c.app ij
  χ ij jk := α_ _ _ _ ≪≫ c.χ ij jk
  ι i := α_ _ _ _ ≪≫ c.ι i
  ω ij jk kl := assocPush_iff.1 (c.endMap.assocPush (λ_ (𝟙 _)) (λ_ (𝟙 _)) (λ_ (𝟙 _))
    (isEquivalence_map_id _) (isEquivalence_map_id _) (isEquivalence_map_id _)
    (G.assocOver σ ij jk kl _ _ _) (hω ij jk kl _ _ _))
  γ ij := c.unitIso_endMap _ ▸ leftPush_iff.1 (c.endMap.leftPush (λ_ (𝟙 _))
    (isEquivalence_map_id _) (G.leftOver σ ij _) (hγ ij _))
  δ ij := c.unitIso_endMap _ ▸ c.endMap.right_triangleComm (λ_ (𝟙 _)) (isEquivalence_map_id _)
    (G.rightOver σ ij _) (hδ ij _)

end StatementNotions.AlgebraicTrifunctor
