/-
The pastings around a unit over one another.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre.Unit
import Canon.Lemmas.Bicategory.OverCoherence

/-!
# Pastings around a unit over one another

The cells by which the unit of a monoidal bicategory passes an object are pasted from unitors and
2-unitors.  A pasting lies over one when its parts do.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace Supplements

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D}

section UnitPaste

variable {b c p₁ p₂ p₃ p₄ p₅ : D} {B C P₁ P₂ P₃ P₄ P₅ : A} {eb : b ⟶ F.obj B} {ec : c ⟶ F.obj C}
  {e₁ : p₁ ⟶ F.obj P₁} {e₂ : p₂ ⟶ F.obj P₂} {e₃ : p₃ ⟶ F.obj P₃} {e₄ : p₄ ⟶ F.obj P₄}
  {e₅ : p₅ ⟶ F.obj P₅}

/-- The comparison of threefold composites from cancelling pairs lies over one. -/
theorem overCell_unitPaste {l₁ : b ⟶ c} {a₁ : b ⟶ p₁} {l : p₁ ⟶ c} {i : c ⟶ p₂} {r : p₂ ⟶ c}
    {a₂ : p₂ ⟶ p₃} {r₂ : p₃ ⟶ c} {i₂ : c ⟶ p₃} {i₁ : c ⟶ p₄} {r₁ : p₄ ⟶ c} {a₃ : p₄ ⟶ p₅}
    {l₂ : p₅ ⟶ c} {h₁ : b ⟶ p₄} {h₂ : p₅ ⟶ p₃}
    {L₁ : B ⟶ C} {A₁ : B ⟶ P₁} {L : P₁ ⟶ C} {I : C ⟶ P₂} {R : P₂ ⟶ C}
    {A₂ : P₂ ⟶ P₃} {R₂ : P₃ ⟶ C} {I₂ : C ⟶ P₃} {I₁ : C ⟶ P₄} {R₁ : P₄ ⟶ C} {A₃ : P₄ ⟶ P₅}
    {L₂ : P₅ ⟶ C} {H₁ : B ⟶ P₄} {H₂ : P₅ ⟶ P₃}
    {nl₁ : l₁ ≫ ec ≅ eb ≫ F.map L₁} {na₁ : a₁ ≫ e₁ ≅ eb ≫ F.map A₁} {nl : l ≫ ec ≅ e₁ ≫ F.map L}
    {ni : i ≫ e₂ ≅ ec ≫ F.map I} {nr : r ≫ ec ≅ e₂ ≫ F.map R} {na₂ : a₂ ≫ e₃ ≅ e₂ ≫ F.map A₂}
    {nr₂ : r₂ ≫ ec ≅ e₃ ≫ F.map R₂} {ni₂ : i₂ ≫ e₃ ≅ ec ≫ F.map I₂}
    {ni₁ : i₁ ≫ e₄ ≅ ec ≫ F.map I₁} {nr₁ : r₁ ≫ ec ≅ e₄ ≫ F.map R₁}
    {na₃ : a₃ ≫ e₅ ≅ e₄ ≫ F.map A₃} {nl₂ : l₂ ≫ ec ≅ e₅ ≫ F.map L₂}
    {nh₁ : h₁ ≫ e₄ ≅ eb ≫ F.map H₁} {nh₂ : h₂ ≫ e₃ ≅ e₅ ≫ F.map H₂}
    {eL : l₁ ≅ a₁ ≫ l} {eR : r ≅ a₂ ≫ r₂} {eM : r₁ ≅ a₃ ≫ l₂} {ε : i ≫ r ≅ 𝟙 c}
    {u₂ : 𝟙 p₃ ≅ r₂ ≫ i₂} {u₁ : 𝟙 c ≅ i₁ ≫ r₁} {s₁ : h₁ ≅ l₁ ≫ i₁} {s₂ : h₂ ≅ l₂ ≫ i₂}
    {EL : L₁ ≅ A₁ ≫ L} {ER : R ≅ A₂ ≫ R₂} {EM : R₁ ≅ A₃ ≫ L₂} {E : I ≫ R ≅ 𝟙 C}
    {U₂ : 𝟙 P₃ ≅ R₂ ≫ I₂} {U₁ : 𝟙 C ≅ I₁ ≫ R₁} {S₁ : H₁ ≅ L₁ ≫ I₁} {S₂ : H₂ ≅ L₂ ≫ I₂}
    (hL : F.OverCell nl₁ (F.compOver na₁ nl) eL.hom EL.hom)
    (hR : F.OverCell nr (F.compOver na₂ nr₂) eR.hom ER.hom)
    (hM : F.OverCell nr₁ (F.compOver na₃ nl₂) eM.hom EM.hom)
    (hε : F.OverCell (F.compOver ni nr) (F.idOver ec) ε.hom E.hom)
    (hu₂ : F.OverCell (F.idOver e₃) (F.compOver nr₂ ni₂) u₂.hom U₂.hom)
    (hu₁ : F.OverCell (F.idOver ec) (F.compOver ni₁ nr₁) u₁.hom U₁.hom)
    (hs₁ : F.OverCell nh₁ (F.compOver nl₁ ni₁) s₁.hom S₁.hom)
    (hs₂ : F.OverCell nh₂ (F.compOver nl₂ ni₂) s₂.hom S₂.hom) :
    F.OverCell (F.compOver na₁ (F.compOver (F.compOver nl ni) na₂))
      (F.compOver nh₁ (F.compOver na₃ nh₂)) (unitPaste eL eR eM ε u₂ u₁ s₁ s₂).hom
      (unitPaste EL ER EM E U₂ U₁ S₁ S₂).hom :=
  .bicategoricalIsoComp (.refl _) <|
    .bicategoricalIsoComp (hL.inv.whiskerRight (F.compOver ni na₂)) <|
    .bicategoricalIsoComp (hu₂.whiskerLeft (F.compOver nl₁ (F.compOver ni na₂))) <|
    .bicategoricalIsoComp ((hR.inv.whiskerRight ni₂).whiskerLeft (F.compOver nl₁ ni)) <|
    .bicategoricalIsoComp (((hε.comp hu₁).whiskerRight ni₂).whiskerLeft nl₁) <|
    .bicategoricalIsoComp ((hM.whiskerRight ni₂).whiskerLeft (F.compOver nl₁ ni₁)) <|
    .bicategoricalIsoComp (hs₂.inv.whiskerLeft (F.compOver nl₁ (F.compOver ni₁ na₃))) <|
    .bicategoricalIsoComp (hs₁.inv.whiskerRight (F.compOver na₃ nh₂)) (.refl _)

end UnitPaste

section UnitorPass

variable {b c d p p₁ p₂ p₃ : D} {B C D₀ P P₁ P₂ P₃ : A} {eb : b ⟶ F.obj B} {ec : c ⟶ F.obj C}
  {ed : d ⟶ F.obj D₀} {ep : p ⟶ F.obj P} {e₁ : p₁ ⟶ F.obj P₁} {e₂ : p₂ ⟶ F.obj P₂}
  {e₃ : p₃ ⟶ F.obj P₃}

/-- The second factor of a composite lies over one. -/
theorem overCell_afterInverse {a : b ⟶ p} {i : p ⟶ b} {r : b ⟶ c} {l : p ⟶ c} {A₀ : B ⟶ P}
    {I : P ⟶ B} {R : B ⟶ C} {L : P ⟶ C} {na : a ≫ ep ≅ eb ≫ F.map A₀}
    {ni : i ≫ eb ≅ ep ≫ F.map I} {nr : r ≫ ec ≅ eb ≫ F.map R} {nl : l ≫ ec ≅ ep ≫ F.map L}
    {c₀ : i ≫ a ≅ 𝟙 p} {e : r ≅ a ≫ l} {C₀ : I ≫ A₀ ≅ 𝟙 P} {E : R ≅ A₀ ≫ L}
    (hc : F.OverCell (F.compOver ni na) (F.idOver ep) c₀.hom C₀.hom)
    (he : F.OverCell nr (F.compOver na nl) e.hom E.hom) :
    F.OverCell nl (F.compOver ni nr) (afterInverse c₀ e).hom (afterInverse C₀ E).hom :=
  (Pseudofunctor.OverCell.leftUnitor_inv nl).comp <| (hc.inv.whiskerRight nl).comp <|
    (Pseudofunctor.OverCell.associator_hom ni na nl).comp (he.inv.whiskerLeft ni)

/-- The change of a unitor lies over one. -/
theorem overCell_changeUnitor {r : b ⟶ c} {a₁ : b ⟶ p₁} {l₁ : p₁ ⟶ c} {j : c ⟶ p₂} {r₁ : p₂ ⟶ c}
    {h : p₁ ⟶ p₂} {a₂ : p₂ ⟶ p₃} {q : p₃ ⟶ c} {R : B ⟶ C} {A₁ : B ⟶ P₁} {L₁ : P₁ ⟶ C}
    {J : C ⟶ P₂} {R₁ : P₂ ⟶ C} {H : P₁ ⟶ P₂} {A₂ : P₂ ⟶ P₃} {Q : P₃ ⟶ C}
    {nr : r ≫ ec ≅ eb ≫ F.map R} {na₁ : a₁ ≫ e₁ ≅ eb ≫ F.map A₁} {nl₁ : l₁ ≫ ec ≅ e₁ ≫ F.map L₁}
    {nj : j ≫ e₂ ≅ ec ≫ F.map J} {nr₁ : r₁ ≫ ec ≅ e₂ ≫ F.map R₁} {nh : h ≫ e₂ ≅ e₁ ≫ F.map H}
    {na₂ : a₂ ≫ e₃ ≅ e₂ ≫ F.map A₂} {nq : q ≫ ec ≅ e₃ ≫ F.map Q}
    {eL : r ≅ a₁ ≫ l₁} {s : h ≅ l₁ ≫ j} {u : 𝟙 c ≅ j ≫ r₁} {eR : r₁ ≅ a₂ ≫ q}
    {EL : R ≅ A₁ ≫ L₁} {S : H ≅ L₁ ≫ J} {U : 𝟙 C ≅ J ≫ R₁} {ER : R₁ ≅ A₂ ≫ Q}
    (hL : F.OverCell nr (F.compOver na₁ nl₁) eL.hom EL.hom)
    (hs : F.OverCell nh (F.compOver nl₁ nj) s.hom S.hom)
    (hu : F.OverCell (F.idOver ec) (F.compOver nj nr₁) u.hom U.hom)
    (hR : F.OverCell nr₁ (F.compOver na₂ nq) eR.hom ER.hom) :
    F.OverCell nr (F.compOver (F.compOver na₁ (F.compOver nh na₂)) nq)
      (changeUnitor eL s u eR).hom (changeUnitor EL S U ER).hom :=
  .bicategoricalIsoComp hL <|
    .bicategoricalIsoComp (hu.whiskerLeft (F.compOver na₁ nl₁)) <|
    .bicategoricalIsoComp ((hs.inv.whiskerRight nr₁).whiskerLeft na₁) <|
    .bicategoricalIsoComp (hR.whiskerLeft (F.compOver na₁ nh)) (.refl _)

/-- The passage of a unitor lies over one. -/
theorem overCell_unitorPass {r : b ⟶ c} {p₀ : b ⟶ p₁} {q₀ : p₁ ⟶ c} {g : c ⟶ d} {g₁ : p₁ ⟶ p₂}
    {q : p₂ ⟶ d} {o : p₂ ⟶ p₃} {l : p₃ ⟶ d} {f : b ⟶ p₃} {R : B ⟶ C} {P₀ : B ⟶ P₁} {Q₀ : P₁ ⟶ C}
    {G : C ⟶ D₀} {G₁ : P₁ ⟶ P₂} {Q : P₂ ⟶ D₀} {O : P₂ ⟶ P₃} {L : P₃ ⟶ D₀} {F₀ : B ⟶ P₃}
    {nr : r ≫ ec ≅ eb ≫ F.map R} {np₀ : p₀ ≫ e₁ ≅ eb ≫ F.map P₀} {nq₀ : q₀ ≫ ec ≅ e₁ ≫ F.map Q₀}
    {ng : g ≫ ed ≅ ec ≫ F.map G} {ng₁ : g₁ ≫ e₂ ≅ e₁ ≫ F.map G₁} {nq : q ≫ ed ≅ e₂ ≫ F.map Q}
    {no : o ≫ e₃ ≅ e₂ ≫ F.map O} {nl : l ≫ ed ≅ e₃ ≫ F.map L} {nf : f ≫ e₃ ≅ eb ≫ F.map F₀}
    {τ : r ≅ p₀ ≫ q₀} {n : g₁ ≫ q ≅ q₀ ≫ g} {e : q ≅ o ≫ l} {κ : f ≅ p₀ ≫ g₁ ≫ o}
    {T : R ≅ P₀ ≫ Q₀} {N : G₁ ≫ Q ≅ Q₀ ≫ G} {E : Q ≅ O ≫ L} {K : F₀ ≅ P₀ ≫ G₁ ≫ O}
    (hτ : F.OverCell nr (F.compOver np₀ nq₀) τ.hom T.hom)
    (hn : F.OverCell (F.compOver ng₁ nq) (F.compOver nq₀ ng) n.hom N.hom)
    (he : F.OverCell nq (F.compOver no nl) e.hom E.hom)
    (hκ : F.OverCell nf (F.compOver np₀ (F.compOver ng₁ no)) κ.hom K.hom) :
    F.OverCell (F.compOver nr ng) (F.compOver nf nl) (unitorPass τ n e κ).hom
      (unitorPass T N E K).hom :=
  .bicategoricalIsoComp (hτ.whiskerRight ng) <|
    .bicategoricalIsoComp (hn.inv.whiskerLeft np₀) <|
    .bicategoricalIsoComp (he.whiskerLeft (F.compOver np₀ ng₁)) (hκ.inv.whiskerRight nl)

end UnitorPass

end Supplements

end
