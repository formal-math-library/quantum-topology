import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Left.Commutation

/-!
# Central images on the whiskered counit of the first triangle

On the images of the two braided categories, the agreement and the movement of the crossed pairing
of units in the whiskered counit are the middle isomorphisms of the composites and the centred
structures.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebra.MopPairing

universe w

attribute [local instance] endofunctorMonoidalCategory CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction tripleRightAction sndSelfLeftAction tripleLeftAction
  fstSelfRightAction prodAssociatorMonoidal

private theorem assoc_image {V : Type*} [Category V] {o₁ o₂ o₃ o₄ p₁ p₂ p₃ : V} {l : o₁ ⟶ o₄}
    {l₁ : o₁ ⟶ o₂} {m₁ : o₂ ⟶ o₃} {m₂ : o₃ ⟶ o₄} {b₂ : o₄ ⟶ p₃} {b₁ : o₃ ⟶ p₂} {N : p₂ ⟶ p₃}
    {l' : o₁ ⟶ p₁} {M : p₁ ⟶ p₂} {R : p₁ ⟶ p₃} (h₁ : l = l₁ ≫ m₁ ≫ m₂)
    (h₂ : m₂ ≫ b₂ = b₁ ≫ N) (h₃ : l₁ ≫ m₁ ≫ b₁ = l' ≫ M) (h₄ : M ≫ N = R) :
    l ≫ b₂ = l' ≫ R := by
  subst h₁
  simp only [Category.assoc]
  rw [h₂, reassoc_of% h₃, h₄]

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C T : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D) [h.functor.IsEquivalence]
  {P : CentralAlgebra A A} {Q : CentralAlgebra B B}
  {γP : CentralAlgebraComposition C D P} {γQ : CentralAlgebraComposition D C Q}
  {γT : CentralAlgebraComposition P C T} {γT' : CentralAlgebraComposition C Q T}
  {l : CentralAlgebraComposition (CentralAlgebra.id A) C C}
  {r : CentralAlgebraComposition C (CentralAlgebra.id B) C}
  (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γP.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))
  (G' : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G'.Monoidal]
  (α' : γQ.proj ⋙ G' ≅ h.copairAction) [NatTrans.IsMonoidal α'.hom]
  (hG' : ∀ m, IsCocontinuousLinear k
    ((G' ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))
  {β : ∀ (c : C.carrier) (d : D.carrier) (g : C.carrier),
      γT.proj.obj (γP.proj.obj (c, d), g) ≅ γT'.proj.obj (c, γQ.proj.obj (d, g))}
  (hβ : CentralAlgebraComposition.IsAssociativity γP γT γQ γT' β)
  (ι : inclRight (CentralAlgebra.id A).carrier C.carrier ⋙ l.proj ≅ 𝟭 C.carrier)
  [NatTrans.IsMonoidal ι.hom]
  (ι' : inclLeft C.carrier (CentralAlgebra.id B).carrier ⋙ r.proj ≅ 𝟭 C.carrier)
  [NatTrans.IsMonoidal ι'.hom]
  {UC : CenteredBimodule C T} {CV : CenteredBimodule T C}
  (nU : HorizontalComposition l γT (h.unit G α hG) C.identityBimodule UC)
  (nV : HorizontalComposition γT' r C.identityBimodule (h.counit G' α' hG') CV)

/-- The inverse of the second middle isomorphism, carrying the unit. -/
noncomputable def leftShiftMid (γQ : CentralAlgebraComposition D C Q) (a : A.carrier) :
    γQ.proj.obj (h.functor.inv.obj (MonoidalOpposite.mop (𝟙_ C.carrier)), C.leftFunctor.obj a) ⟶
      γQ.proj.obj (h.functor.inv.obj (MonoidalOpposite.mop (C.leftFunctor.obj a)), 𝟙_ C.carrier) :=
  γQ.proj.map (η h.functor.inv ×ₘ 𝟙 (C.leftFunctor.obj a)) ≫ γQ.middle.inv.app a ≫
    γQ.proj.map ((h.rightInverseImage a).hom ×ₘ 𝟙 (𝟙_ C.carrier))

include h hβ in
/-- Associativity carries the middle image of `A` to the middle isomorphism of the second
composite. -/
theorem tripleLeftImageMid_tripleAssoc (a : A.carrier) :
    (h.tripleLeftImageMid γP γT a).hom ≫ (β _ _ _).hom =
      (β (𝟙_ C.carrier) (h.functor.inv.obj (MonoidalOpposite.mop (𝟙_ C.carrier)))
          (C.leftFunctor.obj a)).hom ≫
        γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ h.leftShiftMid γQ a) := by
  let R := D.rightFunctor.obj a
  let L := C.leftFunctor.obj a
  let r := (h.rightInverseImage a).hom
  have hm := hβ.middle_snd a
  have hn := hβ.naturality (𝟙 (𝟙_ C.carrier)) r (𝟙 (𝟙_ C.carrier))
  have hn' := hβ.naturality (𝟙 (𝟙_ C.carrier)) (η h.functor.inv) (𝟙 L)
  have hη : η (h.pairsInverse ⋙ γP.proj) ≫ ε γP.proj =
      γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ η h.functor.inv) := by
    rw [Functor.OplaxMonoidal.comp_η, Category.assoc, Functor.Monoidal.η_ε, Category.comp_id]
    exact congrArg γP.proj.map (Prod.ext (by simp) (by simp))
  have aux : ∀ {o₁ o₂ o₃ o₄ o₅ p₁ p₂ p₃ p₄ : T.carrier} (mid : o₃ ≅ o₂) {M : p₃ ⟶ p₂}
      {M' : p₂ ⟶ p₃} {A₀ : o₁ ⟶ o₂} {P₁ : o₃ ⟶ o₄} {βR : o₄ ⟶ p₃} {E : o₂ ⟶ o₅} {β1 : o₅ ⟶ p₂}
      {o₆ : T.carrier} {P₂ : o₄ ⟶ o₆} {PP : o₃ ⟶ o₆} {βm : o₆ ⟶ p₄} {N : p₃ ⟶ p₄}
      {A' : o₁ ⟶ o₅} {βf : o₁ ⟶ p₁} {N' : p₁ ⟶ p₂} {Θ : p₁ ⟶ p₄},
      P₁ ≫ βR ≫ M = mid.hom ≫ E ≫ β1 → M ≫ M' = 𝟙 _ → PP = P₁ ≫ P₂ → P₂ ≫ βm = βR ≫ N →
        A₀ ≫ E = A' → A' ≫ β1 = βf ≫ N' → N' ≫ M' ≫ N = Θ →
          (A₀ ≫ mid.inv ≫ PP) ≫ βm = βf ≫ Θ := by
    intro _ _ _ _ _ _ _ _ _ mid M M' A₀ P₁ βR E β1 _ P₂ PP βm N A' βf N' Θ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    subst h₃ h₅ h₇
    have key : mid.inv ≫ P₁ ≫ βR = E ≫ β1 ≫ M' := by
      rw [Iso.inv_comp_eq, ← reassoc_of% h₁, h₂, Category.comp_id]
    simp only [Category.assoc]
    rw [h₄, reassoc_of% key, ← reassoc_of% h₆]
  refine aux (γT.middle.app a) (M' := γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.middle.inv.app a))
    hm ?_ ?_ hn ?_ hn' ?_
  · exact ((γT'.proj.map_comp _ _).symm.trans (congrArg γT'.proj.map (Prod.ext
      (Category.id_comp _) (γQ.middle.hom_inv_id_app a)))).trans (γT'.proj.map_id _)
  · refine (congrArg γT.proj.map ?_).trans (γT.proj.map_comp
      (γP.rightIso.hom.app a ×ₘ 𝟙 (𝟙_ C.carrier))
      (γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ r) ×ₘ 𝟙 (𝟙_ C.carrier)))
    exact Prod.ext rfl (Category.id_comp _).symm
  · exact (γT.proj.map_comp _ _).symm.trans
      (congrArg γT.proj.map (Prod.ext hη (Category.id_comp _)))
  · refine (congrArg (_ ≫ ·) (γT'.proj.map_comp _ _).symm).trans
      ((γT'.proj.map_comp _ _).symm.trans (congrArg γT'.proj.map (Prod.ext ?_ rfl)))
    exact (Category.id_comp _).trans (Category.id_comp _)

omit [G'.Monoidal] [NatTrans.IsMonoidal α'.hom] in
/-- The middle isomorphism of the second composite acts on `C` by the shift of an image of `A`
between the two sides. -/
theorem leftShiftMid_action
    (hmid : ∀ a, G'.map (γQ.middle.hom.app a) ≫
      α'.hom.app (𝟙_ D.carrier, (C.central.left.obj a).1) =
        α'.hom.app ((D.central.right.obj a).1, 𝟙_ C.carrier) ≫ h.comiddle.hom.app a)
    (a : A.carrier) :
    G'.map (h.leftShiftMid γQ a) ≫
        α'.hom.app
            (h.copairsInverse.obj (MonoidalOpposite.mop (C.leftFunctor.obj a), 𝟙_ C.carrier)) ≫
          C.toTensorCat.twoSidedTensorMop.map (h.copairsInverseIso.hom.app
            (MonoidalOpposite.mop (C.leftFunctor.obj a), 𝟙_ C.carrier)) =
      α'.hom.app (h.copairsInverse.obj (MonoidalOpposite.mop (𝟙_ C.carrier), C.leftFunctor.obj a)) ≫
        C.toTensorCat.twoSidedTensorMop.map (h.copairsInverseIso.hom.app
          (MonoidalOpposite.mop (𝟙_ C.carrier), C.leftFunctor.obj a)) ≫
          (C.toTensorCat.leftShift C.central.left).inv.app a := by
  let R := D.rightFunctor.obj a
  let L := C.leftFunctor.obj a
  let X := C.toTensorCat.twoSidedTensorMop
  let mL : C.carrierᴹᵒᵖ := MonoidalOpposite.mop L
  let e := (h.rightInverseImage a).hom
  have hL : h.functor.map e ≫ h.inverseIso.hom.app mL = h.rightIso.hom.app a := by
    have gen : ∀ (E : D.carrier ≌ C.carrierᴹᵒᵖ) {Z : C.carrierᴹᵒᵖ} (f : E.functor.obj R ⟶ Z),
        E.functor.map (E.unitIso.hom.app R ≫ E.inverse.map f) ≫ E.counitIso.hom.app Z = f :=
      fun E Z f ↦ by simp
    exact gen h.functor.asEquivalence (h.rightIso.hom.app a)
  have hu : h.functor.map (η h.functor.inv) ≫ η h.functor = h.inverseIso.hom.app (𝟙_ _) := by
    have hε := NatTrans.IsMonoidal.unit (τ := h.inverseIso.hom)
    rw [← cancel_epi (ε (h.functor.inv ⋙ h.functor)), hε]
    simp
  have inv₂ : ∀ {o₁ o₂ : Q.carrier} {p₁ p₂ : (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ}
      (m : o₁ ≅ o₂) (n : p₁ ≅ p₂) {q : G'.obj o₁ ⟶ p₁} {p : G'.obj o₂ ⟶ p₂},
      G'.map m.hom ≫ p = q ≫ n.hom → G'.map m.inv ≫ q = p ≫ n.inv := by
    intro _ _ _ _ m n q p he
    rw [Iso.eq_comp_inv, Category.assoc, ← he, ← G'.map_comp_assoc]
    simp
  have inv₃ : ∀ {o₁ o₂ o₃ o₄ : (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ} (c : o₁ ≅ o₄)
      (u : o₂ ≅ o₃) {A₁ : o₁ ⟶ o₂} {A₁' : o₂ ⟶ o₁} {B₁ : o₃ ⟶ o₄} {B₁' : o₄ ⟶ o₃},
      c.hom = A₁ ≫ u.hom ≫ B₁ → A₁ ≫ A₁' = 𝟙 _ → B₁ ≫ B₁' = 𝟙 _ →
        c.inv = B₁' ≫ u.inv ≫ A₁' := by
    intro _ _ _ _ c u A₁ A₁' B₁ B₁' he hA hB
    rw [← cancel_epi c.hom, Iso.hom_inv_id, he]
    simp only [Category.assoc]
    rw [reassoc_of% hB, Iso.hom_inv_id_assoc, hA]
  have hm' := inv₂ (γQ.middle.app a) (h.comiddle.app a) (hmid a)
  have hc := inv₃ (h.comiddle.app a) ((C.toTensorCat.leftShift C.central.left).app a)
    (A₁' := X.map ((inclLeft C.carrierᴹᵒᵖ C.carrier).map (h.rightIso.inv.app a) ≫
      h.coinclLeftIso.inv.app R))
    (B₁' := X.map (h.coinclRightIso.hom.app L)) (h.comiddle_hom_app a)
    ((X.map_comp _ _).symm.trans ((congrArg X.map (Prod.ext ?_ ?_)).trans
      (X.map_id _)))
    ((X.map_comp _ _).symm.trans ((congrArg X.map (h.coinclRightIso.inv_hom_id_app L)).trans
      (X.map_id _)))
  rotate_left
  · change (𝟙 _ ≫ h.rightIso.hom.app a) ≫ h.rightIso.inv.app a ≫ 𝟙 _ = 𝟙 _
    rw [Category.id_comp]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (h.rightIso.hom_inv_id_app a)
  · change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp
  have n₁ := α'.hom.naturality ((η h.functor.inv ×ₘ 𝟙 L) :
    (h.functor.inv.obj (𝟙_ _), L) ⟶ (𝟙_ D.carrier, L))
  have n₂ := α'.hom.naturality ((e ×ₘ 𝟙 (𝟙_ C.carrier)) :
    (R, 𝟙_ C.carrier) ⟶ (h.functor.inv.obj mL, 𝟙_ C.carrier))
  have chain : ∀ {q₀ q₁ q₂ q₃ : Q.carrier}
      {f₁ f₂ f₃ f₄ x₁ x₂ : (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ}
      {a₁ : q₀ ⟶ q₁} {a₂ : q₁ ⟶ q₂} {a₃ : q₂ ⟶ q₃} {α₁ : G'.obj q₀ ⟶ f₁} {p : G'.obj q₁ ⟶ f₂}
      {q : G'.obj q₂ ⟶ f₃} {α₃ : G'.obj q₃ ⟶ f₄} {y₁ : f₁ ⟶ f₂} {c : f₂ ⟶ f₃} {y₃ : f₃ ⟶ f₄}
      {B' : f₂ ⟶ x₁} {u : x₁ ⟶ x₂} {A' : x₂ ⟶ f₃} {J₁ : f₁ ⟶ x₁} {J₃ : f₄ ⟶ x₂},
      G'.map a₁ ≫ p = α₁ ≫ y₁ → G'.map a₂ ≫ q = p ≫ c → G'.map a₃ ≫ α₃ = q ≫ y₃ →
        c = B' ≫ u ≫ A' → y₁ ≫ B' = J₁ → A' ≫ y₃ ≫ J₃ = 𝟙 _ →
          G'.map (a₁ ≫ a₂ ≫ a₃) ≫ α₃ ≫ J₃ = α₁ ≫ J₁ ≫ u := by
    intro _ _ _ _ _ _ _ _ _ _ a₁ a₂ a₃ α₁ p q α₃ y₁ c y₃ B' u A' J₁ J₃ h₁ h₂ h₃ h₄ h₅ h₆
    simp only [G'.map_comp, Category.assoc]
    rw [reassoc_of% h₃, reassoc_of% h₂, reassoc_of% h₁, h₄, ← h₅]
    simp only [Category.assoc, h₆, Category.comp_id]
  refine chain n₁ hm' n₂ hc ?_ ?_
  · exact (X.map_comp _ _).symm.trans (congrArg X.map (Prod.ext hu (Category.id_comp _)))
  · refine (congrArg (_ ≫ ·) (X.map_comp _ _).symm).trans ((X.map_comp _ _).symm.trans
      ((congrArg X.map (Prod.ext ?_ ?_)).trans (X.map_id _)))
    · change (h.rightIso.inv.app a ≫ 𝟙 _) ≫ h.functor.map e ≫ h.inverseIso.hom.app mL = 𝟙 _
      exact ((congrArg (· ≫ _) (Category.comp_id _)).trans (congrArg (_ ≫ ·) hL)).trans
        (h.rightIso.inv_hom_id_app a)
    · change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      simp

omit [G'.Monoidal] [NatTrans.IsMonoidal α'.hom] in
/-- Pairs from the opposite of `C` and `C` act by the composite of the given comparison and the
inverse of the pairing. -/
theorem copairActionInverse_hom_app (u : C.carrierᴹᵒᵖ × C.carrier) :
    (h.copairActionInverse G' α').hom.app u = cocontinuousMopι.map
      (α'.hom.app (h.copairsInverse.obj u) ≫
        C.toTensorCat.twoSidedTensorMop.map (h.copairsInverseIso.hom.app u)) := by
  simp [copairActionInverse]

/-- The agreement of the pair of units at a central object is its crossing past the unit. -/
theorem unitPairRight_agree_snd (z : DrinfeldCenter C.carrier) :
    ((ρ_ _).hom ≫ (z.2.β (𝟙_ C.carrier)).hom) ≫ (λ_ (𝟙_ C.carrier)).inv ▷ z.1 =
      ((unitPairRight C.carrier).agree z.1).hom.2 := by
  rw [DrinfeldCenter.halfBraiding_unit]
  simp only [Category.assoc]
  rfl

/-- On a pair carried to the crossed pair of units, moving is the crossing past the unit. -/
theorem counitPairs_move (x : C.carrier) (c : x ⊗ 𝟙_ C.carrier ⟶ 𝟙_ C.carrier ⊗ x)
    (hc : c = (ρ_ x).hom ≫ (λ_ x).inv) :
    letI := prodLeftAction C.carrier Q.carrier C.identityBimodule.carrier
      (h.counit G' α' hG').carrier
    letI : MonoidalRightAction (C.carrier × (CentralAlgebra.id B).carrier)
        (C.identityBimodule.carrier × (h.counit G' α' hG').carrier) :=
      prodRightAction C.carrier (CentralAlgebra.id B).carrier
    ((𝟙 x ×ₘ (ε γQ.proj ≫ γQ.proj.map (ε h.functor.inv ×ₘ 𝟙 (𝟙_ C.carrier)))) :
        (x, 𝟙_ Q.carrier) ⟶ _) ⊵ₗ ((𝟙_ C.carrier, 𝟙_ C.carrier) :
          C.identityBimodule.carrier × (h.counit G' α' hG').carrier) ≫
      ((h.counitPairsLinear G' α' hG').left ((twoSidedFrame C.carrier).snd.obj x)
        (𝟙_ C.carrier, 𝟙_ C.carrier)).hom ≫ ((unitPairRight C.carrier).move x).hom =
    (c ×ₘ (MonoidalLeftAction.actionUnitIso (C := Q.carrier) (D := (h.counit G' α' hG').carrier)
      (𝟙_ C.carrier)).hom) := by
  subst hc
  refine Prod.ext ?_ ?_
  · change 𝟙 x ▷ (𝟙_ C.carrier) ≫ 𝟙 _ ≫ (ρ_ x).hom ≫ (λ_ x).inv = (ρ_ x).hom ≫ (λ_ x).inv
    simp
  · have hψ : ε (h.copairsInverse ⋙ γQ.proj) =
      ε γQ.proj ≫ γQ.proj.map (ε h.functor.inv ×ₘ 𝟙 (𝟙_ C.carrier)) := by
      refine (Functor.LaxMonoidal.comp_ε _ _).trans (congrArg (_ ≫ ·) ?_)
      exact congrArg γQ.proj.map (Prod.ext (by simp) (by simp))
    have hu := NatTrans.IsMonoidal.unit (τ := (h.copairActionInverse G' α').hom)
    rw [Functor.LaxMonoidal.comp_ε, hψ, Category.assoc] at hu
    have hu' := (Functor.Monoidal.η_ε_assoc (leftEndofunctor G') _).symm.trans
      (congrArg (η (leftEndofunctor G') ≫ ·) hu)
    have hv : (ε (C.toTensorCat.twoSidedTensorMop ⋙ cocontinuousMopι)).unmop.app (𝟙_ C.carrier) ≫
        ((unitPairRight C.carrier).move x).hom.2 = 𝟙 _ := by
      rw [Functor.LaxMonoidal.comp_ε]
      change (𝟙 (𝟙_ C.carrier) ≫ (λ_ (𝟙_ C.carrier)).inv ≫ (ρ_ _).inv) ≫
        (ρ_ _).hom ≫ (λ_ (𝟙_ C.carrier)).hom = 𝟙 (𝟙_ C.carrier)
      simp
    have e := congrArg (fun t ↦ t.unmop.app (𝟙_ C.carrier)) hu'
    refine Eq.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hv).trans (Category.comp_id _))))) ?_
    rfl

/-- On an image of `A`, the agreement in the whiskered counit is the middle isomorphism of the
composites. -/
theorem counitCrossed_agree_leftImage
    (hmid : ∀ a, G'.map (γQ.middle.hom.app a) ≫
      α'.hom.app (𝟙_ D.carrier, (C.central.left.obj a).1) =
        α'.hom.app ((D.central.right.obj a).1, 𝟙_ C.carrier) ≫ h.comiddle.hom.app a)
    (a : A.carrier) :
    ((h.counitCrossed G' α' hG' hβ ι' nV).agree (C.leftFunctor.obj a)).hom =
      (h.tripleLeftImageMid γP γT a).hom ⊵ₗ _ := by
  let := prodLeftAction C.carrier Q.carrier C.identityBimodule.carrier
    (h.counit G' α' hG').carrier
  let : MonoidalRightAction (C.carrier × (CentralAlgebra.id B).carrier)
      (C.identityBimodule.carrier × (h.counit G' α' hG').carrier) :=
    prodRightAction C.carrier (CentralAlgebra.id B).carrier
  let L := C.leftFunctor.obj a
  let θ := h.leftShiftMid γQ a
  let X := C.toTensorCat.twoSidedTensorMop
  have hagree : ((C.toTensorCat.leftShift C.central.left).inv.app a).unmop.hom.app (𝟙_ C.carrier) =
      ((unitPairRight C.carrier).agree L).hom.2 :=
    Eq.trans (by rfl) (unitPairRight_agree_snd (C.central.left.obj a))
  have key := congrArg (fun t ↦ (cocontinuousMopι.map t).unmop.app (𝟙_ C.carrier))
    (h.leftShiftMid_action G' α' hmid a)
  have aux : ∀ {V P' : Type (w + 1)} [Category.{w} V] [Category.{w} P'] (J : P' ⥤ V)
      {o₁ o₂ a₁ a₂ : V}
      {c₁ c₂ d₁ d₂ : P'} (b₁ : o₁ ≅ a₁) (b₂ : o₂ ≅ a₂) (n₁ : a₁ ≅ J.obj c₁) (n₂ : a₂ ≅ J.obj c₂)
      (p₁ : c₁ ≅ d₁) (p₂ : c₂ ≅ d₂) {g : d₁ ⟶ d₂} {l : o₁ ⟶ o₂} {Θ : a₁ ⟶ a₂} {e : c₁ ⟶ c₂},
      l ≫ b₂.hom = b₁.hom ≫ Θ → Θ ≫ n₂.hom = n₁.hom ≫ J.map e → e ≫ p₂.hom = p₁.hom ≫ g →
        (b₁ ≪≫ n₁ ≪≫ J.mapIso p₁).hom ≫ J.map g ≫ (b₂ ≪≫ n₂ ≪≫ J.mapIso p₂).inv = l := by
    intro V P' _ _ J _ _ _ _ _ _ _ _ b₁ b₂ n₁ n₂ p₁ p₂ g l Θ e h₁ h₂ h₃
    simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Category.assoc]
    rw [← J.map_comp_assoc, ← h₃, J.map_comp_assoc, Iso.map_hom_inv_id_assoc, ← reassoc_of% h₂,
      Iso.hom_inv_id_assoc, ← reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id]
  change ((h.counitModel G' α' hG' hβ ι' nV).leftIsoMap ((unitPairRight C.carrier).agree L)).hom = _
  refine aux (Functor.uncurry.obj nV.toFunctor) _ _ _ _ _ _ ?_
    (nV.linearAlong.left_natural_left ((𝟙 (𝟙_ C.carrier) ×ₘ θ) :
      (𝟙_ C.carrier, _) ⟶ (𝟙_ C.carrier, _)) (𝟙_ C.carrier, 𝟙_ C.carrier)) ?_
  · exact (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm.trans
      ((congrArg (fun t ↦ t ⊵ₗ _) (h.tripleLeftImageMid_tripleAssoc hβ a)).trans
        (MonoidalLeftAction.comp_actionHomLeft _ _ _))
  · refine Prod.ext ?_ ?_
    · change 𝟙 (𝟙_ C.carrier) ▷ (𝟙_ C.carrier) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      simp
    · have e₁ := congrArg (fun t ↦ t.unmop.app (𝟙_ C.carrier))
        (h.copairActionInverse_hom_app G' α' (MonoidalOpposite.mop (𝟙_ C.carrier), L))
      have e₂ := congrArg (fun t ↦ t.unmop.app (𝟙_ C.carrier))
        (h.copairActionInverse_hom_app G' α' (MonoidalOpposite.mop L, 𝟙_ C.carrier))
      refine Eq.trans (congrArg (_ ≫ ·) e₂) ((key.trans (congrArg
        (fun t ↦ (cocontinuousMopι.map t).unmop.app (𝟙_ C.carrier))
        (Category.assoc _ _ _).symm)).trans ?_)
      exact congrArg₂ (· ≫ ·) e₁.symm hagree

/-- On an image of `A`, moving in the whiskered counit is the centred structure of the first
braided category. -/
theorem counitCrossed_move_leftImage
    (hr' : ∀ a : A.carrier, r.leftIso.hom.app a ≫ ι'.hom.app ((C.central.left.obj a).1) = 𝟙 _)
    (a : A.carrier) :
    (CV.centeredLeft.iso a ((nV.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier))).hom =
      (h.tripleLeftImageSnd γP γT a).hom ⊵ₗ _ ≫
        ((h.counitCrossed G' α' hG' hβ ι' nV).move (C.leftFunctor.obj a)).hom := by
  let := prodLeftAction C.carrier Q.carrier C.identityBimodule.carrier
    (h.counit G' α' hG').carrier
  let : MonoidalRightAction (C.carrier × (CentralAlgebra.id B).carrier)
      (C.identityBimodule.carrier × (h.counit G' α' hG').carrier) :=
    prodRightAction C.carrier (CentralAlgebra.id B).carrier
  let L := C.leftFunctor.obj a
  let J := Functor.uncurry.obj nV.toFunctor
  let ψ := ε γQ.proj ≫ γQ.proj.map (ε h.functor.inv ×ₘ 𝟙 (𝟙_ C.carrier))
  have hl : (h.tripleLeftImageSnd γP γT a).hom ≫ (β _ _ _).hom =
      γT'.leftIso.hom.app a ≫ γT'.proj.map (𝟙 L ×ₘ ψ) := by
    have hn := hβ.naturality (𝟙 L) (ε h.functor.inv) (𝟙 (𝟙_ C.carrier))
    have e : (h.tripleLeftImageSnd γP γT a).hom = γT.leftIso.hom.app a ≫
        γT.proj.map (γP.leftIso.hom.app a ×ₘ 𝟙 (𝟙_ C.carrier)) ≫
          γT.proj.map (γP.proj.map (𝟙 L ×ₘ ε h.functor.inv) ×ₘ 𝟙 (𝟙_ C.carrier)) :=
      congrArg (_ ≫ ·) ((congrArg γT.proj.map (show
        ((γP.leftIso.hom.app a ≫ γP.proj.map (𝟙 L ×ₘ ε h.functor.inv)) ×ₘ 𝟙 (𝟙_ C.carrier)) =
          (γP.leftIso.hom.app a ×ₘ 𝟙 (𝟙_ C.carrier)) ≫
            (γP.proj.map (𝟙 L ×ₘ ε h.functor.inv) ×ₘ 𝟙 (𝟙_ C.carrier)) from
        Prod.ext rfl (Category.id_comp _).symm)).trans
        (γT.proj.map_comp _ _))
    exact assoc_image e hn (hβ.leftIso a) ((γT'.proj.map_comp _ _).symm.trans
      (congrArg γT'.proj.map (Prod.ext (Category.id_comp _) rfl)))
  have hi : ι'.inv.app L = r.leftIso.hom.app a :=
    (cancel_mono (ι'.hom.app L)).1 ((ι'.inv_hom_id_app L).trans (hr' a).symm)
  have aux : ∀ {V P' : Type (w + 1)} [Category.{w} V] [Category.{w} P'] (J : P' ⥤ V)
      {o o' q₁ a₁ a₂ : V} {c₁ c₂ d₂ d : P'} {cL : o ⟶ q₁} {S : o ⟶ o'} (b : o' ≅ a₂)
      (n₁ : a₁ ≅ J.obj c₁) (n₂ : a₂ ≅ J.obj c₂) (p : c₂ ≅ d₂) (i : q₁ ≅ J.obj d)
      {l : o ⟶ a₁} {Θ : a₁ ⟶ a₂} {e : c₁ ⟶ c₂} {mv : d₂ ⟶ d} {u : c₁ ⟶ d},
      cL ≫ i.hom = l ≫ n₁.hom ≫ J.map u → S ≫ b.hom = l ≫ Θ →
        Θ ≫ n₂.hom = n₁.hom ≫ J.map e → e ≫ p.hom ≫ mv = u →
          cL = S ≫ (b ≪≫ n₂ ≪≫ J.mapIso p).hom ≫ J.map mv ≫ i.inv := by
    intro V P' _ _ J _ _ _ _ _ _ _ _ _ cL S b n₁ n₂ p i l Θ e mv u h₁ h₂ h₃ h₄
    simp only [← Category.assoc, Iso.eq_comp_inv]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% h₂, reassoc_of% h₃, h₁, ← h₄]
    simp
  change _ = _ ≫ (((h.counitModel G' α' hG' hβ ι' nV).left
    ((twoSidedFrame C.carrier).snd.obj L) (𝟙_ C.carrier, 𝟙_ C.carrier)).hom ≫
      J.map ((unitPairRight C.carrier).move L).hom ≫
        ((h.counitModel G' α' hG' hβ ι' nV).right (𝟙_ C.carrier, 𝟙_ C.carrier) L).inv)
  refine aux J (l := γT'.leftIso.hom.app a ⊵ₗ _)
    (u := ((C.identityBimodule.centeredLeft.iso a (𝟙_ C.carrier)).hom ×ₘ
      (MonoidalLeftAction.actionUnitIso (C := Q.carrier) (D := (h.counit G' α' hG').carrier)
        (𝟙_ C.carrier)).hom))
    _ _ _ _ _ ?_ ?_
    (nV.linearAlong.left_natural_left ((𝟙 L ×ₘ ψ) :
      (L, 𝟙_ Q.carrier) ⟶ (L, _)) (𝟙_ C.carrier, 𝟙_ C.carrier)) ?_
  · refine Eq.trans (congrArg (_ ≫ ·) ?_) (nV.centeredLeft a (𝟙_ C.carrier) (𝟙_ C.carrier))
    change _ ⊴ᵣ ι'.inv.app L ≫ (nV.rightIso _ _ _).hom ≫ (nV.toFunctor.map (𝟙 _)).app _ ≫
      (nV.toFunctor.obj _).map _ = _
    rw [hi]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (NatTrans.congr_app
      (nV.toFunctor.map_id _) _)).trans (Category.id_comp _)))
  · exact (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm.trans
      ((congrArg (fun t ↦ t ⊵ₗ _) hl).trans
        (MonoidalLeftAction.comp_actionHomLeft _ _ _))
  · exact h.counitPairs_move G' α' hG' L _
      (DrinfeldCenter.halfBraiding_unit (C.central.left.obj a).2)

/-- On an image of `B`, agreeing and moving in the whiskered counit give the centred structure of
the second braided category. -/
theorem counitCrossed_rightImage
    (hr : ∀ b : B.carrier,
      r.middle.hom.app b = ι'.hom.app ((C.central.right.obj b).1) ≫ r.rightIso.hom.app b)
    (b : B.carrier) :
    (CV.centeredRight.iso b ((nV.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier))).hom =
      (h.tripleRightImageFst γP γT b).hom ⊵ₗ _ ≫
        ((h.counitCrossed G' α' hG' hβ ι' nV).agree (C.rightFunctor.obj b)).hom ≫
          (h.tripleRightImageMid γP γT b).inv ⊵ₗ _ ≫
            ((h.counitCrossed G' α' hG' hβ ι' nV).move (C.rightFunctor.obj b)).hom := by
  let := prodLeftAction C.carrier Q.carrier C.identityBimodule.carrier
    (h.counit G' α' hG').carrier
  let : MonoidalRightAction (C.carrier × (CentralAlgebra.id B).carrier)
      (C.identityBimodule.carrier × (h.counit G' α' hG').carrier) :=
    prodRightAction C.carrier (CentralAlgebra.id B).carrier
  let R := C.rightFunctor.obj b
  let J := Functor.uncurry.obj nV.toFunctor
  let ψ := ε γQ.proj ≫ γQ.proj.map (ε h.functor.inv ×ₘ 𝟙 (𝟙_ C.carrier))
  let φ := γQ.proj.map (η h.functor.inv ×ₘ 𝟙 (𝟙_ C.carrier)) ≫ η γQ.proj
  let ρ' := γQ.rightIso.hom.app b ≫ γQ.proj.map (ε h.functor.inv ×ₘ 𝟙 R)
  let χ := γQ.leftIso.hom.app b ≫
    γQ.proj.map ((h.leftInverseImage b).hom ×ₘ 𝟙 (𝟙_ C.carrier))
  let N := h.counit G' α' hG'
  have hF : (h.tripleRightImageFst γP γT b).hom ≫ (β _ _ _).hom =
      γT'.rightIso.hom.app b ≫ γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ ρ') := by
    have hn := hβ.naturality (𝟙 (𝟙_ C.carrier)) (ε h.functor.inv) (𝟙 R)
    have hε : ε (h.pairsInverse ⋙ γP.proj) =
        ε γP.proj ≫ γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ ε h.functor.inv) := by
      refine (Functor.LaxMonoidal.comp_ε _ _).trans (congrArg (_ ≫ ·) ?_)
      exact congrArg γP.proj.map (Prod.ext (by simp) (by simp))
    have e : (h.tripleRightImageFst γP γT b).hom = γT.rightIso.hom.app b ≫
        γT.proj.map (ε γP.proj ×ₘ 𝟙 R) ≫
          γT.proj.map (γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ ε h.functor.inv) ×ₘ 𝟙 R) :=
      congrArg (_ ≫ ·) ((congrArg γT.proj.map (show
        (ε (h.pairsInverse ⋙ γP.proj) ×ₘ 𝟙 R) = (ε γP.proj ×ₘ 𝟙 R) ≫
          (γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ ε h.functor.inv) ×ₘ 𝟙 R) from
        Prod.ext hε (Category.id_comp _).symm)).trans (γT.proj.map_comp _ _))
    exact assoc_image e hn (hβ.rightIso b) ((γT'.proj.map_comp _ _).symm.trans
      (congrArg γT'.proj.map (Prod.ext (Category.id_comp _) rfl)))
  have hM : (h.tripleRightImageMid γP γT b).hom ≫ (β _ _ _).hom =
      (β R (h.functor.inv.obj (MonoidalOpposite.mop (𝟙_ C.carrier))) (𝟙_ C.carrier)).hom ≫
        γT'.proj.map (𝟙 R ×ₘ φ) ≫ γT'.middle.hom.app b ≫
          γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ χ) := by
    have hn₁ := hβ.naturality (𝟙 R) (η h.functor.inv) (𝟙 (𝟙_ C.carrier))
    have hn₂ := hβ.naturality (𝟙 (𝟙_ C.carrier)) (h.leftInverseImage b).hom (𝟙 (𝟙_ C.carrier))
    have e : (h.tripleRightImageMid γP γT b).hom =
        γT.proj.map (γP.proj.map (𝟙 R ×ₘ η h.functor.inv) ×ₘ 𝟙 (𝟙_ C.carrier)) ≫
          γT.proj.map (γP.middle.hom.app b ×ₘ 𝟙 (𝟙_ C.carrier)) ≫
            γT.proj.map (γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ (h.leftInverseImage b).hom) ×ₘ
              𝟙 (𝟙_ C.carrier)) :=
      (congrArg γT.proj.map (show ((γP.proj.map (𝟙 R ×ₘ η h.functor.inv) ≫ γP.middle.hom.app b ≫
          γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ (h.leftInverseImage b).hom)) ×ₘ 𝟙 (𝟙_ C.carrier)) =
        (γP.proj.map (𝟙 R ×ₘ η h.functor.inv) ×ₘ 𝟙 (𝟙_ C.carrier)) ≫
        (γP.middle.hom.app b ×ₘ 𝟙 (𝟙_ C.carrier)) ≫
          (γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ (h.leftInverseImage b).hom) ×ₘ 𝟙 (𝟙_ C.carrier)) from
        Prod.ext rfl ((Category.id_comp _).trans (Category.id_comp _)).symm)).trans
          ((γT.proj.map_comp _ _).trans (congrArg (_ ≫ ·) (γT.proj.map_comp _ _)))
    have comb : ∀ {o₁ o₂ o₃ o₄ p₁ p₂ p₃ p₄ p₅ p₆ : T.carrier} {lS : o₁ ⟶ o₄} {m₁ : o₁ ⟶ o₂}
        {m₂ : o₂ ⟶ o₃} {m₃ : o₃ ⟶ o₄} {b₄ : o₄ ⟶ p₆} {b₁ : o₁ ⟶ p₁} {b₂ : o₂ ⟶ p₂}
        {b₃ : o₃ ⟶ p₅} {N₁ : p₁ ⟶ p₂} {N₂ : p₂ ⟶ p₃} {M : p₃ ⟶ p₄} {N₃ : p₄ ⟶ p₅}
        {N₄ : p₅ ⟶ p₆} {L₁ : p₁ ⟶ p₃} {L₂ : p₄ ⟶ p₆},
        lS = m₁ ≫ m₂ ≫ m₃ → m₁ ≫ b₂ = b₁ ≫ N₁ → m₂ ≫ b₃ = b₂ ≫ N₂ ≫ M ≫ N₃ →
          m₃ ≫ b₄ = b₃ ≫ N₄ → N₁ ≫ N₂ = L₁ → N₃ ≫ N₄ = L₂ → lS ≫ b₄ = b₁ ≫ L₁ ≫ M ≫ L₂ := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆
      subst h₁ h₅ h₆
      simp only [Category.assoc]
      rw [h₄, reassoc_of% h₃, reassoc_of% h₂]
    exact comb e hn₁ (hβ.middle_fst b) hn₂
      ((γT'.proj.map_comp _ _).symm.trans
        (congrArg γT'.proj.map (Prod.ext (Category.id_comp _) rfl)))
      ((γT'.proj.map_comp _ _).symm.trans
        (congrArg γT'.proj.map (Prod.ext (Category.id_comp _) rfl)))
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    simp only [ψ, φ, Category.assoc]
    rw [← γQ.proj.map_comp_assoc]
    refine (congrArg (fun t ↦ ε γQ.proj ≫ γQ.proj.map t ≫ η γQ.proj) ?_).trans
      (show ε γQ.proj ≫ γQ.proj.map (𝟙 _) ≫ η γQ.proj = 𝟙 _ by simp)
    exact Prod.ext (Functor.Monoidal.ε_η _) (Category.id_comp _)
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    simp only [ψ, φ, Category.assoc, Functor.Monoidal.η_ε_assoc]
    exact (γQ.proj.map_comp _ _).symm.trans ((congrArg γQ.proj.map
      (Prod.ext (Functor.Monoidal.η_ε _) (Category.id_comp _))).trans (γQ.proj.map_id _))
  have hi : r.rightIso.hom.app b = ι'.inv.app R ≫ r.middle.hom.app b := by
    rw [hr b]
    exact (ι'.inv_hom_id_app_assoc _ _).symm
  have aux : ∀ {V P' : Type (w + 1)} [Category.{w} V] [Category.{w} P'] (J : P' ⥤ V)
      {o q of_ om os af am as_ ar al a₁ : V} {cf cm cs cr cl c₁ df dm ds d d₀ : P'}
      {cR : o ⟶ q} {S : o ⟶ of_} (Rm : os ≅ om) (b₁ : of_ ≅ af) (b₂ : om ≅ am) (b₃ : os ≅ as_)
      (nF : af ≅ J.obj cf) (nM : am ≅ J.obj cm) (nS : as_ ≅ J.obj cs) (nR : ar ≅ J.obj cr)
      (nL : al ≅ J.obj cl) (n₁ : a₁ ≅ J.obj c₁) (pf : cf ≅ df) (pm : cm ≅ dm) (ps : cs ≅ ds)
      (i : q ≅ J.obj d) (W : J.obj d ≅ J.obj d₀) (eL : cl ≅ d₀) (M : a₁ ≅ al)
      {ag : df ⟶ dm} {mv : ds ⟶ d} {lr : o ⟶ ar} {Θr : ar ⟶ af} {er : cr ⟶ cf} {Θl : al ⟶ am}
      {el : cl ⟶ cm} {Ψ : a₁ ⟶ as_} {Φ : as_ ⟶ a₁} {es : c₁ ⟶ cs} {eR : cr ⟶ d₀} {eM : c₁ ⟶ d},
      cR ≫ i.hom ≫ W.hom = lr ≫ nR.hom ≫ J.map eR →
        M.hom ≫ nL.hom ≫ J.map eL.hom = n₁.hom ≫ J.map eM ≫ W.hom →
          S ≫ b₁.hom = lr ≫ Θr → Θr ≫ nF.hom = nR.hom ≫ J.map er →
            Rm.hom ≫ b₂.hom = b₃.hom ≫ Φ ≫ M.hom ≫ Θl → Θl ≫ nM.hom = nL.hom ≫ J.map el →
              Ψ ≫ Φ = 𝟙 _ → Φ ≫ Ψ = 𝟙 _ → Ψ ≫ nS.hom = n₁.hom ≫ J.map es →
                es ≫ ps.hom ≫ mv = eM → er ≫ pf.hom ≫ ag = eR ≫ eL.inv ≫ el ≫ pm.hom →
          cR = S ≫ ((b₁ ≪≫ nF ≪≫ J.mapIso pf).hom ≫ J.map ag ≫
            (b₂ ≪≫ nM ≪≫ J.mapIso pm).inv) ≫ Rm.inv ≫
              ((b₃ ≪≫ nS ≪≫ J.mapIso ps).hom ≫ J.map mv ≫ i.inv) := by
    intro V P' _ _ J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cR S Rm b₁ b₂ b₃ nF nM nS nR nL n₁
      pf pm ps i W eL M ag mv lr Θr er Θl el Ψ Φ es eR eM h₁ h₂ h₃ h₄ h₅ h₆ hΨΦ hΦΨ h₇ h₈ h₉
    have k₁ : J.map er ≫ J.map pf.hom ≫ J.map ag ≫ J.map pm.inv =
        J.map eR ≫ J.map eL.inv ≫ J.map el := by
      simp only [← J.map_comp]
      rw [reassoc_of% h₉, Iso.hom_inv_id, Category.comp_id]
    have k₂ : J.map el ≫ nM.inv = nL.inv ≫ Θl := by
      rw [Iso.comp_inv_eq, Category.assoc, h₆, Iso.inv_hom_id_assoc]
    have k₃ : Θl ≫ b₂.inv ≫ Rm.inv ≫ b₃.hom = M.inv ≫ Ψ := by
      have e₁ : Φ ≫ M.hom ≫ Θl ≫ b₂.inv ≫ Rm.inv ≫ b₃.hom = 𝟙 _ := by
        rw [← cancel_epi b₃.hom, Category.comp_id, ← reassoc_of% h₅]
        simp
      rw [← cancel_epi M.hom, Iso.hom_inv_id_assoc]
      refine (Category.id_comp _).symm.trans ?_
      rw [← hΨΦ, Category.assoc, e₁, Category.comp_id]
    have k₄ : M.inv ≫ n₁.hom ≫ J.map eM = nL.hom ≫ J.map eL.hom ≫ W.inv := by
      simp only [← Category.assoc, Iso.eq_comp_inv]
      simp only [Category.assoc]
      rw [← h₂, Iso.inv_hom_id_assoc]
    simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Category.assoc]
    rw [reassoc_of% h₃, reassoc_of% h₄, reassoc_of% k₁, reassoc_of% k₂, reassoc_of% k₃,
      reassoc_of% h₇, ← J.map_comp_assoc ps.hom, ← J.map_comp_assoc es, h₈, reassoc_of% k₄,
      Iso.inv_hom_id_assoc, ← J.map_comp_assoc eL.inv, Iso.inv_hom_id, J.map_id,
      Category.id_comp, ← reassoc_of% h₁]
    simp
  change _ = _ ≫ (((h.counitModel G' α' hG' hβ ι' nV).left
      ((twoSidedFrame C.carrier).fst.obj R) (𝟙_ C.carrier, 𝟙_ C.carrier)).hom ≫
        J.map ((unitPairRight C.carrier).agree R).hom ≫
          ((h.counitModel G' α' hG' hβ ι' nV).left
            ((twoSidedFrame C.carrier).mid.obj R) (𝟙_ C.carrier, 𝟙_ C.carrier)).inv) ≫
    _ ≫ (((h.counitModel G' α' hG' hβ ι' nV).left
      ((twoSidedFrame C.carrier).snd.obj R) (𝟙_ C.carrier, 𝟙_ C.carrier)).hom ≫
        J.map ((unitPairRight C.carrier).move R).hom ≫
          ((h.counitModel G' α' hG' hβ ι' nV).right (𝟙_ C.carrier, 𝟙_ C.carrier) R).inv)
  let act := MonoidalLeftAction.actionRight T.carrier
    ((nV.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier))
  refine aux J (act.mapIso (h.tripleRightImageMid γP γT b)) _ _ _ _ _ _
    (nV.linearAlong.left (𝟙_ C.carrier, (Q.central.right.obj b).1) (𝟙_ C.carrier, 𝟙_ C.carrier))
    (nV.linearAlong.left (𝟙_ C.carrier, (Q.central.left.obj b).1) (𝟙_ C.carrier, 𝟙_ C.carrier))
    (nV.linearAlong.left (R, 𝟙_ Q.carrier) (𝟙_ C.carrier, 𝟙_ C.carrier))
    _ _ _ _
    (show J.obj ((𝟙_ C.carrier ⊗ R : C.carrier), (𝟙_ C.carrier : N.carrier)) ≅
        J.obj ((𝟙_ C.carrier : C.carrier), 𝟙_ C.carrier ⊙ᵣ b) from
      nV.balance (𝟙_ C.carrier) b (𝟙_ C.carrier) ≪≫
        (nV.toFunctor.obj (𝟙_ C.carrier)).mapIso (N.centeredLeft.iso b (𝟙_ C.carrier)))
    (Iso.prod (MonoidalLeftAction.actionUnitIso (C := C.carrier)
      (D := C.identityBimodule.carrier) (𝟙_ C.carrier)) (N.centeredLeft.iso b (𝟙_ C.carrier)))
    (act.mapIso (γT'.middle.app b))
    (lr := γT'.rightIso.hom.app b ⊵ₗ _)
    (Ψ := γT'.proj.map (𝟙 R ×ₘ ψ) ⊵ₗ _) (Φ := γT'.proj.map (𝟙 R ×ₘ φ) ⊵ₗ _)
    (eR := (MonoidalLeftAction.actionUnitIso (C := C.carrier)
      (D := C.identityBimodule.carrier) (𝟙_ C.carrier)).hom ×ₘ
        (N.centeredRight.iso b (𝟙_ C.carrier)).hom)
    (eM := (C.identityBimodule.centeredRight.iso b (𝟙_ C.carrier)).hom ×ₘ
      (MonoidalLeftAction.actionUnitIso (C := Q.carrier) (D := N.carrier) (𝟙_ C.carrier)).hom)
    ?_ ?_ ?_
    (nV.linearAlong.left_natural_left ((𝟙 (𝟙_ C.carrier) ×ₘ ρ') :
      (𝟙_ C.carrier, (Q.central.right.obj b).1) ⟶ (𝟙_ C.carrier, _))
      (𝟙_ C.carrier, 𝟙_ C.carrier))
    ?_
    (nV.linearAlong.left_natural_left ((𝟙 (𝟙_ C.carrier) ×ₘ χ) :
      (𝟙_ C.carrier, (Q.central.left.obj b).1) ⟶ (𝟙_ C.carrier, _))
      (𝟙_ C.carrier, 𝟙_ C.carrier))
    ?_ ?_
    (nV.linearAlong.left_natural_left ((𝟙 R ×ₘ ψ) : (R, 𝟙_ Q.carrier) ⟶ (R, _))
      (𝟙_ C.carrier, 𝟙_ C.carrier))
    (h.counitPairs_move G' α' hG' R _ ?_) ?_
  · have comb : ∀ {o q t₀ t₁ t₂ t₃ t₄ a x y z w : CV.carrier} {cR : o ⟶ q} {u : q ⟶ t₀}
        {ri : t₀ ⟶ t₁} {i₁ : t₁ ⟶ t₂} {ρN : t₁ ⟶ t₂} {bal : t₂ ⟶ t₃} {cL : t₃ ⟶ t₄}
        {M : t₀ ⟶ a} {R₁ : a ⟶ x} {ρC : x ⟶ t₄} {rr : q ⟶ a} {l : o ⟶ y} {n : y ⟶ z}
        {g : z ⟶ w} {f : w ⟶ t₄} {e : z ⟶ t₄},
        cR ≫ rr ≫ R₁ ≫ ρC = l ≫ n ≫ g ≫ f → u ≫ M = rr → i₁ = ρN →
          ri ≫ ρN ≫ bal ≫ cL = M ≫ R₁ ≫ ρC → g ≫ f = e →
            cR ≫ (u ≫ ri ≫ i₁) ≫ bal ≫ cL = l ≫ n ≫ e := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅
      subst h₃ h₅
      simp only [Category.assoc]
      rw [h₄, reassoc_of% h₂, h₁]
    exact comb (nV.centeredRight b (𝟙_ C.carrier) (𝟙_ C.carrier))
      ((MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans
        (congrArg (fun t ↦ _ ⊴ᵣ t) hi.symm))
      ((congrArg (· ≫ _) (NatTrans.congr_app (nV.toFunctor.map_id _) _)).trans
        (Category.id_comp _))
      (nV.rightIso_middle b (𝟙_ C.carrier) (𝟙_ C.carrier))
      ((nV.toFunctor.map _).naturality _)
  · have comb : ∀ {o a x y w₁ w₂ w₃ z : CV.carrier} {M : o ⟶ a} {n : a ⟶ x} {f : x ⟶ y}
        {cL : y ⟶ z} {n₁ : o ⟶ w₁} {g₁ : w₁ ⟶ w₂} {g₂ : w₂ ⟶ w₃} {bal : w₃ ⟶ y},
        n₁ ≫ g₁ ≫ g₂ ≫ bal = M ≫ n ≫ f →
          M ≫ n ≫ f ≫ cL = n₁ ≫ (g₁ ≫ g₂) ≫ bal ≫ cL := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
      simp only [Category.assoc]
      rw [← reassoc_of% h]
    exact comb (nV.leftIso_middle b (𝟙_ C.carrier) (𝟙_ C.carrier))
  · exact (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm.trans
      ((congrArg (fun t ↦ t ⊵ₗ _) hF).trans (MonoidalLeftAction.comp_actionHomLeft _ _ _))
  · refine (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm.trans
      ((congrArg (fun t ↦ t ⊵ₗ _) hM).trans ((MonoidalLeftAction.comp_actionHomLeft _ _ _).trans
        (congrArg (_ ≫ ·) ((MonoidalLeftAction.comp_actionHomLeft _ _ _).trans
          (congrArg (_ ≫ ·) (MonoidalLeftAction.comp_actionHomLeft _ _ _))))))
  · exact (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm.trans
      ((congrArg (fun t ↦ t ⊵ₗ _) ((γT'.proj.map_comp _ _).symm.trans
        ((congrArg γT'.proj.map (Prod.ext (Category.id_comp _) hψφ)).trans
          (γT'.proj.map_id _)))).trans (MonoidalLeftAction.id_actionHomLeft _ _))
  · exact (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm.trans
      ((congrArg (fun t ↦ t ⊵ₗ _) ((γT'.proj.map_comp _ _).symm.trans
        ((congrArg γT'.proj.map (Prod.ext (Category.id_comp _) hφψ)).trans
          (γT'.proj.map_id _)))).trans (MonoidalLeftAction.id_actionHomLeft _ _))
  · exact (DrinfeldCenter.halfBraiding_unit (C.central.right.obj b).2)
  · refine Prod.ext ?_ ?_
    · change 𝟙 (𝟙_ C.carrier) ▷ (𝟙_ C.carrier) ≫ 𝟙 _ ≫ 𝟙 _ =
        (λ_ (𝟙_ C.carrier)).hom ≫ (λ_ (𝟙_ C.carrier)).inv ≫
          𝟙 (𝟙_ C.carrier) ▷ (𝟙_ C.carrier) ≫ 𝟙 _
      simp
    let X := C.toTensorCat.twoSidedTensorMop
    let mR : C.carrierᴹᵒᵖ := MonoidalOpposite.mop R
    let κL := (h.counitLeftIso G' α').app b
    have hu : h.functor.map (ε h.functor.inv) ≫ h.inverseIso.hom.app (𝟙_ _) = η h.functor := by
      have hε := NatTrans.IsMonoidal.unit (τ := h.inverseIso.hom)
      rw [← cancel_epi (ε h.functor)]
      simpa using hε
    have hL : h.functor.map (h.leftInverseImage b).hom ≫ h.inverseIso.hom.app mR =
        h.leftIso.hom.app b := by
      have gen : ∀ (E : D.carrier ≌ C.carrierᴹᵒᵖ) (d : D.carrier) {Z : C.carrierᴹᵒᵖ}
          (f : E.functor.obj d ⟶ Z),
          E.functor.map (E.unitIso.hom.app d ≫ E.inverse.map f) ≫ E.counitIso.hom.app Z = f :=
        fun E d Z f ↦ by simp
      exact gen h.functor.asEquivalence _ (h.leftIso.hom.app b)
    have act : ∀ {u : C.carrierᴹᵒᵖ × C.carrier} {v : D.carrier × C.carrier} {o : Q.carrier}
        (p : o ⟶ γQ.proj.obj v) (f : v ⟶ h.copairsInverse.obj u)
        {i : (h.functor.prod (𝟭 C.carrier)).obj v ⟶ u},
        (h.functor.prod (𝟭 C.carrier)).map f ≫ h.copairsInverseIso.hom.app u = i →
          G'.map (p ≫ γQ.proj.map f) ≫ α'.hom.app (h.copairsInverse.obj u) ≫
              X.map (h.copairsInverseIso.hom.app u) =
            G'.map p ≫ α'.hom.app v ≫ X.map i := by
      intro u v o p f i hi
      subst hi
      rw [G'.map_comp, Category.assoc, X.map_comp]
      refine congrArg (_ ≫ ·) ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (α'.hom.naturality f)).trans (Category.assoc _ _ _))
    have kR := (congrArg cocontinuousMopι.map
      (act (u := (MonoidalOpposite.mop (𝟙_ C.carrier), R)) (v := (𝟙_ D.carrier, R))
        (γQ.rightIso.hom.app b) (ε h.functor.inv ×ₘ 𝟙 R) (i := h.coinclRightIso.hom.app R)
        (Prod.ext hu (Category.id_comp _)))).trans (h.counitRightIso_hom_app G' α' b).symm
    have kL := (congrArg cocontinuousMopι.map
      (act (u := (mR, 𝟙_ C.carrier)) (v := (D.leftFunctor.obj b, 𝟙_ C.carrier))
        (γQ.leftIso.hom.app b) ((h.leftInverseImage b).hom ×ₘ 𝟙 (𝟙_ C.carrier))
        (i := h.coinclLeftIso.hom.app (D.leftFunctor.obj b) ≫
          (inclLeft C.carrierᴹᵒᵖ C.carrier).map (h.leftIso.hom.app b))
        (Prod.ext (hL.trans (Category.id_comp _).symm) rfl))).trans
      (h.counitLeftIso_hom_app G' α' b).symm
    have comb : ∀ {r₀ r₁ r₂ r₃ r₄ l₀ l₁ : C.carrier} {a : r₀ ⟶ r₁} {s : r₁ ⟶ r₂} {g : r₂ ⟶ r₄}
        {k₁ : r₀ ⟶ r₂} {w : r₂ ⟶ r₃} {x : l₀ ⟶ l₁} {z : l₁ ⟶ r₄} (u : r₄ ≅ r₃) (k₂ : l₀ ≅ r₄),
        a ≫ s = k₁ → x ≫ z = k₂.hom → w ≫ u.inv = g →
          a ≫ s ≫ g = (k₁ ≫ w) ≫ (u.inv ≫ k₂.inv) ≫ x ≫ z := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ u k₂ h₁ h₂ h₃
      subst h₁ h₃
      simp [h₂]
    have e₁ := congrArg (fun t ↦ t.unmop.app (𝟙_ C.carrier))
      (h.copairActionInverse_hom_app G' α' (MonoidalOpposite.mop (𝟙_ C.carrier), R))
    have e₂ := congrArg (fun t ↦ t.unmop.app (𝟙_ C.carrier))
      (h.copairActionInverse_hom_app G' α' (mR, 𝟙_ C.carrier))
    exact comb (whiskerRightIso (λ_ (𝟙_ C.carrier)) R) (κL.unmop.app (𝟙_ C.carrier))
      ((congrArg (_ ≫ ·) e₁).trans (congrArg (fun t ↦ t.unmop.app (𝟙_ C.carrier)) kR))
      ((congrArg (_ ≫ ·) e₂).trans (congrArg (fun t ↦ t.unmop.app (𝟙_ C.carrier)) kL))
      (unitPairRight_agree_snd (C.central.right.obj b))

end Canon.CentralAlgebra.MopPairing
