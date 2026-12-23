import Canon.Other.Proofs.FactorizationHomology.MomentMap
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Naturality
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Slides

/-!
# The pentagon for the action at a puncture

The slide by which two objects acting one after the other are their tensor product satisfies the
pentagon: the two ways of sliding three discs down are homotopic, so the associator of the cocone
carries the one to the other.

## Main results

* `Canon.MarkedInterval.JoinCoconeIso.assocIso_pentagon`: the pentagon at every family of discs.
-/

open CategoryTheory Limits MonoidalCategory Topology

noncomputable section

namespace Canon

universe w v u vE uE uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1} {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {σ : DiscCocone k A E (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
  {act : A ⥤ E ⥤ E}

namespace MarkedInterval.JoinCoconeIso

variable (T : JoinCoconeIso d.punctureInterval σ act) {r : ℕ}
  (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
  (a b c : A) (X : Fin r → A)

/-- The slide of the first two of three acting objects, with the third marked disc beside it. -/
def joinedFusion :
    σ.value.obj (d.punctureInterval.join (r + 2)
        (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e)))
        (Fin.cons c (Fin.cons b (Fin.cons a X))) ⟶
      σ.value.obj (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))
        (Fin.cons c (Fin.cons (a ⊗ b) X)) :=
  σ.carry (fixFirst (swapFirst r)) (d.joinedSlide e)
      ((DiscTuple.cons_fixFirst A c (swapFirst r) _).symm.trans
        (congrArg (fun W => (Fin.cons c W : Fin (r + 3) → A))
          (DiscTuple.cons_swapFirst a b X).symm)) ≫
    (σ.value.cast (d.punctureInterval.join_pair (d.punctureInterval.join r e))
      (X' := Fin.cons a (Fin.cons b (Fin.cons c X)) ∘ rotateThree r)
      (DiscTuple.cons_rotateThree _ _ _ _)).hom ≫
    (DiscValue.relabelAt (σ.relabel (rotateThree r)) _
      (Fin.cons a (Fin.cons b (Fin.cons c X)))).hom ≫
    (DiscValue.fuseAt σ.fuse _ (Fin.cons a (Fin.cons b (Fin.cons c X)))).hom ≫
    (σ.value.cast rfl (X' := Fin.cons c (Fin.cons (a ⊗ b) X) ∘ swapFirst r)
      (DiscTuple.cons_swapFirst _ _ _)).hom ≫
    (DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons c (Fin.cons (a ⊗ b) X))).hom

/-- Beside a third marked disc the slide of the first two is their fusion there. -/
theorem comparisonAt_slide :
    (act.obj c).map (slide e a b X) ≫
        (T.comparisonAt (d.punctureInterval.join r e) c (Fin.cons (a ⊗ b) X)).hom =
      (T.comparisonAt _ c _).hom ≫ joinedFusion e a b c X := by
  have hf := congrArg Iso.hom
    (T.comparison_fuse (d.punctureInterval.join r e) c a b X)
  simp only [Iso.trans_hom] at hf
  refine (congrArg (· ≫ _) ((act.obj c).map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) hf).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (T.comparisonAt_carry _ _ c _)).trans ?_
  exact Category.assoc _ _ _

omit [Preadditive E] in
theorem comp₃ {X₀ X₁ X₂ X₃ Y₁ Y₂ Z : E} {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂} {h : X₂ ⟶ X₃} {f' : X₀ ⟶ Y₁}
    {g' : Y₁ ⟶ Y₂} {h' : Y₂ ⟶ X₃} {l : X₃ ⟶ Z} (w : f ≫ g ≫ h = f' ≫ g' ≫ h') :
    f ≫ g ≫ h ≫ l = f' ≫ g' ≫ h' ≫ l := by
  simp only [← Category.assoc] at w ⊢
  rw [w]

omit [Preadditive E] in
theorem slide_chain {P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ Q₁ Q₂ U₁ U₂ U₃ U₄ V₁ V₂ : E}
    {c₁ : P₀ ⟶ P₁} {k : P₁ ⟶ P₂} {R : P₂ ⟶ P₃} {c₂ : P₁ ⟶ P₃} {F : P₃ ⟶ P₄} {k₂ : P₄ ⟶ P₅}
    {R₂ : P₅ ⟶ P₆} {s₂ : P₆ ⟶ P₇} {F₂ : P₇ ⟶ P₈} {α : P₈ ⟶ U₄} {t : P₃ ⟶ Q₁} {G : Q₁ ⟶ P₇}
    {t' : Q₁ ⟶ Q₂} {k₃ : Q₂ ⟶ V₁} {R₃ : V₁ ⟶ V₂} {c₄ : Q₂ ⟶ V₂} {F₃ : V₂ ⟶ U₁} {k₄ : U₁ ⟶ U₂}
    {R₄ : U₂ ⟶ U₃} {F₄ : U₃ ⟶ U₄} {W₁ W₂ : E} {s₁ : P₀ ⟶ W₁} {F₅ : W₁ ⟶ W₂} {s₃ : W₂ ⟶ U₃}
    {t'' : W₁ ⟶ V₂} (hk : k ≫ R = c₂) (hF : F ≫ k₂ ≫ R₂ ≫ s₂ = t ≫ G)
    (hA : G ≫ F₂ ≫ α = t' ≫ k₃ ≫ R₃ ≫ F₃ ≫ k₄ ≫ R₄ ≫ F₄) (hk' : k₃ ≫ R₃ = c₄)
    (hG : F₅ ≫ s₃ = t'' ≫ F₃ ≫ k₄ ≫ R₄) (hh : c₁ ≫ c₂ ≫ t ≫ t' ≫ c₄ = s₁ ≫ t'') :
    (c₁ ≫ k ≫ R ≫ F ≫ k₂ ≫ R₂) ≫ (s₂ ≫ F₂) ≫ α = (s₁ ≫ F₅) ≫ s₃ ≫ F₄ := by
  simp only [Category.assoc]
  rw [reassoc_of% hk, reassoc_of% hF, hA, reassoc_of% hk', reassoc_of% hh, reassoc_of% hG]

/-- The two ways of fusing three slid discs agree. -/
theorem slide_slide :
    joinedFusion (σ := σ) e a b c X ≫ slide e (a ⊗ b) c X ≫
        (σ.value.mapIso (d.punctureInterval.join r e) (DiscTuple.consIso (α_ a b c) X)).hom =
      slide (d.punctureInterval.join r e) b c (Fin.cons a X) ≫ slide e a (b ⊗ c) X := by
  show (_ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _) ≫ (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _ ≫ _
  have hassoc := congrArg Iso.hom (σ.fuse_assoc (d.punctureInterval.join r e) a b c X)
  simp only [Iso.trans_hom] at hassoc
  have hF : (DiscValue.fuseAt σ.fuse ((DiscConfiguration.relabel (swapFirst r)).precomp
        (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e)))
        (Fin.cons a (Fin.cons b (Fin.cons c X)))).hom ≫
      (σ.value.cast rfl (X' := Fin.cons c (Fin.cons (a ⊗ b) X) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _)).hom ≫
      (DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons c (Fin.cons (a ⊗ b) X))).hom ≫
      σ.carry (swapFirst r) (d.punctureInterval.motionAt e).symm
        (DiscTuple.cons_swapFirst (a ⊗ b) c X).symm =
    (σ.value.transport ((d.punctureInterval.motionAt e).symm.map
        (DiscConfiguration.pair (r + 1)).precomp.continuous) _).hom ≫
      (DiscValue.fuseAt σ.fuse _ (Fin.cons a (Fin.cons b (Fin.cons c X)))).hom := by
    rw [σ.relabelAt_hom_carry]
    refine (congrArg (_ ≫ ·) (σ.cast_transport_cast _ _ _)).trans ?_
    exact σ.fuseAt_transport _ _
  have hG : (DiscValue.fuseAt σ.fuse _ (Fin.cons b (Fin.cons c (Fin.cons a X)))).hom ≫
      σ.carry (swapFirst r) (d.punctureInterval.motionAt e).symm
        (DiscTuple.cons_swapFirst a (b ⊗ c) X).symm =
    (σ.value.transport (((d.punctureInterval.motionAt e).map
        ((DiscConfiguration.pair (r + 1)).precomp.continuous.comp
          (DiscConfiguration.relabel (swapFirst r)).precomp.continuous)).symm.cast
        (congrArg (DiscConfiguration.pair (r + 1)).precomp
          (d.relabel_swapFirst_relabel_swapFirst
            (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))).symm) rfl) _).hom ≫
      (DiscValue.fuseAt σ.fuse _ (Fin.cons b (Fin.cons c (Fin.cons a X)))).hom ≫
      (σ.value.cast rfl (X' := Fin.cons a (Fin.cons (b ⊗ c) X) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _)).hom ≫
      (DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons a (Fin.cons (b ⊗ c) X))).hom := by
    refine (congrArg (_ ≫ ·) (σ.carry_eq_transport_relabelAt
      (DiscEmbeddings.swapFirst_mul_swapFirst r) _ (DiscTuple.cons_swapFirst a (b ⊗ c) X).symm
      (d.relabel_swapFirst_relabel_swapFirst _).symm (DiscTuple.cons_swapFirst _ _ _))).trans ?_
    exact comp₃ (σ.fuseAt_cast_transport _ _ _ _)
  have hh : σ.carry (fixFirst (swapFirst r)) (d.joinedSlide e)
        ((DiscTuple.cons_fixFirst A c (swapFirst r) _).symm.trans
          (congrArg (fun W => (Fin.cons c W : Fin (r + 3) → A))
            (DiscTuple.cons_swapFirst a b X).symm)) ≫
      σ.carry (rotateThree r)⁻¹
        ((Path.refl _).cast (d.relabel_rotateThree_inv_join_pair e) rfl)
        ((congrArg (· ∘ ⇑(rotateThree r)⁻¹) (DiscTuple.cons_rotateThree c a b X)).trans
          (funext fun i => congrArg (Fin.cons a (Fin.cons b (Fin.cons c X)) : Fin (r + 3) → A)
            ((rotateThree r).apply_symm_apply i))) ≫
      (σ.value.transport (d.fusedSlide e) (Fin.cons a (Fin.cons b (Fin.cons c X)))).hom ≫
      σ.carry (rotateThree r)⁻¹
        ((Path.refl _).cast (DiscConfiguration.relabel_symm_precomp _ _) rfl)
        ((congrArg (· ∘ ⇑(rotateThree r)⁻¹) (DiscTuple.cons_rotateThree a b c X)).trans
          (funext fun i => congrArg (Fin.cons b (Fin.cons c (Fin.cons a X)) : Fin (r + 3) → A)
            ((rotateThree r).apply_symm_apply i))) =
    σ.carry (swapFirst (r + 1)) (d.innerSlide e)
      (DiscTuple.cons_swapFirst b c (Fin.cons a X)).symm := by
    rw [σ.transport_eq_carry, ← Category.assoc, σ.carry_comp, ← Category.assoc]
    erw [σ.carry_comp, σ.carry_comp]
    exact σ.carry_eq_of_homotopic (DiscEmbeddings.slide_permutation r) (d.homotopic_slides e) _ _
  refine slide_chain (σ.cast_relabelAt_eq_carry _ _ _) hF hassoc
      (σ.cast_relabelAt_eq_carry _ _ _) hG ?_
  refine Eq.trans ?_ (σ.carry_transport _ _ _ _).symm
  refine Eq.trans ?_ hh
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (σ.value.transport_trans _ _ _).symm)))

theorem assocIso_pentagon :
    (act.obj c).map (T.assocIso e a b X).hom ≫ (T.assocIso e (a ⊗ b) c X).hom ≫
        (act.map (α_ a b c).hom).app _ =
      (act.obj c).map ((act.obj b).map (T.comparisonAt e a X).hom) ≫
        (T.assocIso (d.punctureInterval.join r e) b c (Fin.cons a X)).hom ≫
        (act.obj (b ⊗ c)).map (T.comparisonAt e a X).inv ≫
        (T.assocIso e a (b ⊗ c) X).hom := by
  simp only [assocIso_hom, Functor.map_comp, Category.assoc]
  rw [T.comparisonAt_consIso, Iso.map_inv_hom_id_assoc, Iso.map_inv_hom_id_assoc,
    Iso.inv_hom_id_assoc, reassoc_of% T.comparisonAt_slide e a b c X,
    reassoc_of% slide_slide (σ := σ) e a b c X]

end MarkedInterval.JoinCoconeIso

end Canon

end
