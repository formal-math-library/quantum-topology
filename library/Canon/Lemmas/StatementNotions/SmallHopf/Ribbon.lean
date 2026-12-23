/-
The category `Rep_q(G)` at a root of unity is a ribbon category.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.Moment
import Canon.Lemmas.StatementNotions.SmallHopf.DualTwistValue
import Canon.Lemmas.StatementNotions.SmallHopf.HighestFixed
import Canon.Lemmas.StatementNotions.SmallHopf.WeylTwist

/-!
# `Rep_q(G)` at a root of unity is a ribbon category

The dual of the twist of the R-matrix is a twist, and it agrees with the twist on highest weight
vectors.  At a root of unity two such twists are equal.  So the double braiding at the coevaluation
of an object is the inverse square of the twist.

## Main results

* `StatementNotions.SmallHopf.isRibbon_braidTwist`: the twist is a ribbon structure.
* `StatementNotions.SmallHopf.isDoubleBraidingTwist`: the double braiding at the coevaluation.
-/

open CategoryTheory MonoidalCategory QuantumGroup ChainFactorization
open FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Vacuum (IsDoubleBraidingTwist)

noncomputable section

namespace StatementNotions.SmallHopf

/-- In a ribbon category the double braiding at the coevaluation is the inverse square of the
twist. -/
theorem coevaluation_comp_braiding_comp_braiding {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (X : C) : η_ X (Xᘁ) ≫ (β_ X (Xᘁ)).hom ≫ (β_ (Xᘁ : C) X).hom =
      η_ X (Xᘁ) ≫ (θ.inv.app X ≫ θ.inv.app X) ▷ (Xᘁ : C) := by
  let f : X ≅ X := θ.app X
  have h1 : η_ X (Xᘁ) ≫ θ.hom.app (X ⊗ (Xᘁ : C)) = η_ X (Xᘁ) := by
    refine (θ.hom.naturality (η_ X (Xᘁ : C))).trans ?_
    rw [hθ.1.app_unit]
    exact Category.id_comp _
  have h2 : θ.hom.app (X ⊗ (Xᘁ : C)) = (β_ X (Xᘁ)).hom ≫ (β_ (Xᘁ : C) X).hom ≫
      f.hom ▷ (Xᘁ : C) ≫ X ◁ f.homᘁ := by
    rw [← MonoidalCategory.tensorHom_def]
    exact (hθ.1 X (Xᘁ : C)).trans (congrArg (fun g => _ ≫ _ ≫ (f.hom ⊗ₘ g)) (hθ.2 X).symm)
  have h3 : η_ X (Xᘁ) ≫ X ◁ f.homᘁ = η_ X (Xᘁ) ≫ f.hom ▷ (Xᘁ : C) :=
    coevaluation_comp_rightAdjointMate f.hom
  have h4 : X ◁ f.homᘁ ≫ X ◁ f.invᘁ = 𝟙 (X ⊗ (Xᘁ : C)) := by
    rw [← whiskerLeft_comp, ← comp_rightAdjointMate, f.inv_hom_id, rightAdjointMate_id,
      whiskerLeft_id]
  have h5 : η_ X (Xᘁ) ≫ X ◁ f.invᘁ = η_ X (Xᘁ) ≫ f.inv ▷ (Xᘁ : C) :=
    coevaluation_comp_rightAdjointMate f.inv
  rw [h2] at h1
  have h6 := congrArg (· ≫ X ◁ f.invᘁ ≫ f.inv ▷ (Xᘁ : C)) h1
  simp only [Category.assoc, reassoc_of% h4, reassoc_of% h5, ← comp_whiskerRight, f.hom_inv_id,
    id_whiskerRight, Category.comp_id] at h6
  exact h6

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  [hq : Fact (G.IsFrobeniusOrder q)]

/-- **`Rep_q(G)` is a ribbon category** at a root of unity. -/
theorem isRibbon_braidTwist (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) :
    letI := braided (isRMatrixFamily_rFamily D); TensorCat.IsRibbon (braidTwist D) := by
  let _ := braided (isRMatrixFamily_rFamily D)
  have hθ : TensorCat.IsTwist (braidTwist D) :=
    FreeLusztigRep.isTwist_twist (0 : Λ →+ ZMod 2) fun _ => rfl
  obtain ⟨t, ht, htd⟩ := FurtherNotions.ModuliAlgebra.exists_dual_twist hθ
  have h1 (V : FreeLusztigRep G ℂ q) (hV : V.obj.smallInvariants = ⊤) : t.hom.app V = 𝟙 V := by
    let p := FreeLusztigRep.pivotalIso (k := ℂ) (q := q) (0 : Λ →+ ZMod 2) (fun _ => rfl) V
    have h2 : (braidTwist D).hom.app Vᘁ = 𝟙 (Vᘁ : FreeLusztigRep G ℂ q) :=
      braidTwist_app_eq_id hD (smallInvariants_dualFree hV)
    have h3 : t.hom.app ((Vᘁ : FreeLusztigRep G ℂ q)ᘁ) = 𝟙 _ := by
      rw [htd, h2, rightAdjointMate_id]
      rfl
    have h4 := t.hom.naturality p.hom
    rw [h3] at h4
    exact (cancel_mono p.hom).1
      (h4.symm.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  obtain ⟨h, hh, hth⟩ := exists_isGroupLikeElem hD ht h1
  have h2 (V : FreeLusztigRep G ℂ q) (v : V.obj.V) : ((braidTwist D).inv.app V).hom.1
      (((braidTwist D).hom.app V).hom.1 v) = v :=
    congrArg (fun f : V ⟶ V => f.hom.1 v) ((braidTwist D).hom_inv_id_app V)
  have h3 (V : FreeLusztigRep G ℂ q) : rep V h = 1 := by
    refine rep_eq_one hh (fun V => ⟨t.hom.app V ≫ (braidTwist D).inv.app V, ?_⟩) (fun x hx => ?_) V
    · exact LinearMap.ext fun v => (congrArg ((braidTwist D).inv.app V).hom.1
        (LinearMap.congr_fun (hth V) v)).trans (h2 V _)
    · obtain ⟨V, v, hv0, hv, hE, hθv⟩ := exists_braidTwist_apply D hx
      refine ⟨V, v, hv0, hv, fun i => hE i 1 one_ne_zero, ?_⟩
      have h4 : ((braidTwist D).hom.app V).hom.1 (rep V h v) = ((braidTwist D).hom.app V).hom.1 v :=
        (LinearMap.congr_fun (hth V) v).symm.trans
          ((dualTwist_apply D htd V hv hE).trans hθv.symm)
      rw [← h2 V (rep V h v), h4, h2]
  refine ⟨hθ, fun X => (htd X).symm.trans ?_⟩
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext ((hth _).trans ?_))
  rw [h3]
  rfl

/-- **The double braiding at the coevaluation** is the inverse square of the twist. -/
theorem isDoubleBraidingTwist (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) :
    IsDoubleBraidingTwist D := by
  intro V
  have : Module.Finite ℂ V.obj.V := V.property.1
  let _ := braided (isRMatrixFamily_rFamily D)
  let W : FreeLusztigRep G ℂ q := Vᘁ
  have h := congrArg (fun f : 𝟙_ _ ⟶ V ⊗ W => f.hom.1 (1 : ℂ))
    (coevaluation_comp_braiding_comp_braiding (isRibbon_braidTwist hD) V)
  rw [← ShortProofs.CharacterVariety.Model.coevaluation_one, twistSqInv_eq]
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (braiding_apply (isRMatrixFamily_rFamily D) W V _).symm
  exact congrArg (fun t => TensorProduct.comm ℂ W.obj.V V.obj.V (rMatrix D W V t))
    (braiding_apply (isRMatrixFamily_rFamily D) V W _).symm

end StatementNotions.SmallHopf

end
