import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.LoopOperation

/-!
# Motions of two discs where the value at one disc is known

When the value at one disc is a functor of the label, a motion of the standard pair of discs acts
there on the products as it acts at the pair, read through fusion.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main definitions

* `Canon.DiscCocone.oneDiscIso`: the value at one disc from that at the family of one disc.

## Main results

* `Canon.DiscCocone.loopMap_comp_oneDiscIso`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscCocone

universe w v u uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}
  {σ : DiscCocone k A E o} {e₁ : DiscEmbeddings o 1} {F : A ⥤ E}

open ModuleCocone (standard entry entry_obj_zero)

/-- The value at one disc, from the value at the family of the disc as a functor of the label. -/
def oneDiscIso (ψ : (σ.value 1).obj ⟨e₁⟩ ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ F) :
    σ.oneDisc e₁ ≅ F :=
  NatIso.ofComponents
    (fun x => ψ.app ((entry A).obj x) ≪≫ F.mapIso (eqToIso (entry_obj_zero A x))) fun {x y} f => by
    have h₂ : (entry A).map f 0 ≫ eqToHom (entry_obj_zero A y) =
        eqToHom (entry_obj_zero A x) ≫ f := by
      simp only [entry, DiscTuple.update, dif_pos]
      have key : ∀ {p q a b : A} {g : a ⟶ b} (h₁ : p = a) (h₂ : b = q) (h₃ : q = b),
          (eqToHom h₁ ≫ g ≫ eqToHom h₂) ≫ eqToHom h₃ = eqToHom h₁ ≫ g := by
        intro p q a b g h₁ h₂ h₃
        subst h₁ h₂
        simp
      exact key _ _ _
    have key : ∀ {W W' P P' Z Z' : E} {Vf : W ⟶ W'} {ψy : W' ⟶ P'} {ey : P' ⟶ Z'} {ψx : W ⟶ P}
        {ex : P ⟶ Z} {Ff : Z ⟶ Z'} {Fm : P ⟶ P'}, Vf ≫ ψy = ψx ≫ Fm → Fm ≫ ey = ex ≫ Ff →
        Vf ≫ ψy ≫ ey = (ψx ≫ ex) ≫ Ff := by
      intro W W' P P' Z Z' Vf ψy ey ψx ex Ff Fm h h'
      rw [reassoc_of% h, h', Category.assoc]
    exact key (ψ.hom.naturality ((entry A).map f))
      ((F.map_comp _ _).symm.trans ((congrArg F.map h₂).trans (F.map_comp _ _)))

variable (ψ : (σ.value 1).obj ⟨e₁⟩ ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ F)

/-- The comparison of a family of one disc with one disc, read by the value there. -/
theorem standardIsoOne_comp_oneDiscIso (Y : Fin 1 → A) :
    (σ.standardIsoOne e₁).hom.app Y ≫ (oneDiscIso ψ).hom.app (Y 0 ⊗ 𝟙_ A) =
      ψ.hom.app Y ≫ F.map (ρ_ (Y 0)).inv := by
  have key : ∀ {W W' P' U V V' Q' : E} {m : W ⟶ W'} {r : W' ⟶ U} {φ' : U ⟶ V'} {φ : W' ⟶ V}
      {Fr : V ⟶ V'} {ψW : W' ⟶ P'} {e : P' ⟶ V} {ψY : W ⟶ Q'} {Fm : Q' ⟶ P'} {u : Q' ⟶ V},
      r ≫ φ' = φ ≫ Fr → φ = ψW ≫ e → m ≫ ψW = ψY ≫ Fm → Fm ≫ e = u →
      (m ≫ r) ≫ φ' = ψY ≫ u ≫ Fr := by
    intro W W' P' U V V' Q' m r φ' φ Fr ψW e ψY Fm u h₁ h₂ h₃ h₄
    rw [Category.assoc, h₁, h₂, Category.assoc, reassoc_of% h₃, reassoc_of% h₄]
  refine (key ((oneDiscIso ψ).hom.naturality (ρ_ (Y 0)).inv) rfl
    (ψ.hom.naturality ((ModuleCocone.entryEvalIso A).inv.app Y))
    ((F.map_comp _ _).symm.trans (congrArg F.map (eqToHom_trans
      (entry_obj_zero A (Y 0)).symm (entry_obj_zero A (Y 0)))))).trans ?_
  exact congrArg (ψ.hom.app Y ≫ ·) ((congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _))

/-- Where a motion of the standard pair is read through fusion as an endomorphism of the value of
the product, it acts by it at one disc. -/
theorem loopMap_comp_oneDiscIso (p : standard e₁ 2 ⟶ standard e₁ 2) (x y : A)
    (g : F.obj (x ⊗ y) ⟶ F.obj (x ⊗ y))
    (h : ((σ.value 2).map p).app ![x, y] ≫ ((σ.fuse 0).hom.app (standard e₁ 1)).app ![x, y] ≫
        ψ.hom.app ((DiscTuple.merge A 0).obj ![x, y]) =
      ((σ.fuse 0).hom.app (standard e₁ 1)).app ![x, y] ≫
        ψ.hom.app ((DiscTuple.merge A 0).obj ![x, y]) ≫ g) :
    σ.loopMap p x y ≫ (oneDiscIso ψ).hom.app (x ⊗ y) =
      (oneDiscIso ψ).hom.app (x ⊗ y) ≫ g := by
  have hu : (α_ x y (𝟙_ A)).hom ≫ x ◁ (ρ_ y).hom = (ρ_ (x ⊗ y)).hom := by simp
  have key : ∀ {V₂ V₁ O₁ O₂ O₃ P Q : E} {Vp : V₂ ⟶ V₂} {S' : O₂ ⟶ V₂} {S : V₂ ⟶ O₂}
      {fu : V₂ ⟶ V₁} {one : V₁ ⟶ O₁} {al : O₁ ⟶ O₂} {w : O₂ ⟶ O₃} {w' : O₃ ⟶ O₂} {φ : O₃ ⟶ P}
      {φ₁ : O₁ ⟶ Q} {Fr : Q ⟶ P} {ψm : V₁ ⟶ P} {g : P ⟶ P},
      S = fu ≫ one ≫ al → S' ≫ S = 𝟙 _ → w' ≫ w = 𝟙 _ → (al ≫ w) ≫ φ = φ₁ ≫ Fr →
      one ≫ φ₁ ≫ Fr = ψm → Vp ≫ fu ≫ ψm = fu ≫ ψm ≫ g →
      (w' ≫ (S' ≫ Vp ≫ S) ≫ w) ≫ φ = φ ≫ g := by
    intro V₂ V₁ O₁ O₂ O₃ P Q Vp S' S fu one al w w' φ φ₁ Fr ψm g hS hS' hw hn hone h
    have hΦ : S ≫ w ≫ φ = fu ≫ ψm := by
      rw [hS, ← hone, ← hn]
      simp only [Category.assoc]
    simp only [Category.assoc]
    rw [hΦ, h, ← reassoc_of% hΦ, reassoc_of% hS', reassoc_of% hw]
  refine key (φ₁ := (oneDiscIso ψ).hom.app ((x ⊗ y) ⊗ 𝟙_ A)) (Fr := F.map (ρ_ (x ⊗ y)).hom) rfl
    (Iso.inv_hom_id_app (σ.standardIso e₁ 2) ![x, y]) ?_ ?_ ?_ h
  · rw [← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id]
  · exact (congrArg (· ≫ _) (((σ.oneDisc e₁).map_comp _ _).symm.trans
      (congrArg (σ.oneDisc e₁).map hu))).trans ((oneDiscIso ψ).hom.naturality (ρ_ (x ⊗ y)).hom)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (standardIsoOne_comp_oneDiscIso ψ ((DiscTuple.merge A 0).obj ![x, y]))).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.comp_id _))
    exact congrArg (_ ≫ ·) ((F.map_comp _ _).symm.trans
      ((congrArg F.map (ρ_ (x ⊗ y)).inv_hom_id).trans (F.map_id _)))

end Canon.DiscCocone

end
