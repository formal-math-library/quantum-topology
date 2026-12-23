import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleCode
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.RestrictionEquivalence

/-!
# Bimodule functors and their codes

Bimodule functors and transformations between finite bimodule categories are the same as between
their codes: passing to the codes is an equivalence of categories.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon

universe w v u v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

section Conjugation

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M' : Type u₃} [Category.{v₃} M'] [Abelian M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory k C D M']
  {M : Type u₄} [Category.{v₄} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₅} [Category.{v₅} N] [Abelian N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  {N' : Type u₆} [Category.{v₆} N'] [Abelian N'] [Linear k N']
  [MonoidalLeftAction C N'] [MonoidalRightAction D N'] [BimoduleCategory k C D N']

/-- A bimodule equivalence is an equivalence of the underlying categories. -/
theorem BimoduleFunctor.isEquivalence_toFunctor {P : BimoduleFunctor k C D M' M}
    (hP : P.IsBimoduleEquivalence) : P.toFunctor.IsEquivalence := by
  obtain ⟨G, ⟨a⟩, ⟨b⟩⟩ := hP
  exact (CategoryTheory.Equivalence.mk P.toFunctor G.toFunctor
    ⟨a.inv.toNatTrans, a.hom.toNatTrans, congrArg (fun t ↦ t.toNatTrans) a.inv_hom_id,
      congrArg (fun t ↦ t.toNatTrans) a.hom_inv_id⟩
    ⟨b.hom.toNatTrans, b.inv.toNatTrans, congrArg (fun t ↦ t.toNatTrans) b.hom_inv_id,
      congrArg (fun t ↦ t.toNatTrans) b.inv_hom_id⟩).isEquivalence_functor

/-- Conjugation by equivalences of bimodule categories is an equivalence of categories of
bimodule functors. -/
theorem BimoduleFunctor.isEquivalence_conjugate {P : BimoduleFunctor k C D M' M}
    {Q : BimoduleFunctor k C D N N'} (hP : P.IsBimoduleEquivalence)
    (hQ : Q.IsBimoduleEquivalence) : (BimoduleFunctor.conjugate P Q).IsEquivalence := by
  have := isEquivalence_toFunctor hP
  have := isEquivalence_toFunctor hQ
  let W := (Functor.whiskeringLeft M' M N).obj P.toFunctor ⋙
    (Functor.whiskeringRight M' N N').obj Q.toFunctor
  have : (BimoduleFunctor.conjugate P Q).Faithful := ⟨fun {_ _} η θ h ↦
    BimoduleFunctor.hom_ext (W.map_injective
      (congrArg (fun t ↦ BimoduleTransformation.toNatTrans t) h :))⟩
  have : (BimoduleFunctor.conjugate P Q).Full := by
    refine ⟨fun {F G} θ ↦ ?_⟩
    let t : F.toFunctor ⟶ G.toFunctor := W.preimage θ.toNatTrans
    have ht : W.map t = θ.toNatTrans := W.map_preimage _
    have hθ : ∀ x : M', θ.toNatTrans.app x = Q.toFunctor.map (t.app (P.toFunctor.obj x)) :=
      fun x ↦ (NatTrans.congr_app ht x).symm
    refine ⟨⟨t, fun c m ↦ ?_, fun m d ↦ ?_⟩, BimoduleFunctor.hom_ext ht⟩
    · let x := P.toFunctor.objPreimage m
      let φ := P.toFunctor.objObjPreimageIso m
      have h : (μₗ Q.toFunctor c (F.toFunctor.obj (P.toFunctor.obj x)) ≫ Q.toFunctor.map
            (μₗ F.toFunctor c _ ≫ F.toFunctor.map (μₗ P.toFunctor c x))) ≫
              Q.toFunctor.map (t.app (P.toFunctor.obj (c ⊙ₗ x))) =
          c ⊴ₗ Q.toFunctor.map (t.app (P.toFunctor.obj x)) ≫
            μₗ Q.toFunctor c (G.toFunctor.obj (P.toFunctor.obj x)) ≫ Q.toFunctor.map
              (μₗ G.toFunctor c _ ≫ G.toFunctor.map (μₗ P.toFunctor c x)) := by
        have := θ.left_comm c x
        rw [hθ, hθ] at this
        exact this
      rw [Category.assoc, μₗ_naturality_right_assoc, ← Functor.map_comp,
        ← Functor.map_comp, cancel_epi] at h
      have h' := Q.toFunctor.map_injective h
      rw [Category.assoc, t.naturality, ← Category.assoc, ← Category.assoc, cancel_mono] at h'
      rw [← cancel_epi (c ⊴ₗ F.toFunctor.map φ.hom), μₗ_naturality_right_assoc, t.naturality,
        reassoc_of% h', ← μₗ_naturality_right, ← MonoidalLeftAction.actionHomRight_comp_assoc,
        ← t.naturality, MonoidalLeftAction.actionHomRight_comp_assoc]
    · let x := P.toFunctor.objPreimage m
      let φ := P.toFunctor.objObjPreimageIso m
      have h : (μᵣ Q.toFunctor (F.toFunctor.obj (P.toFunctor.obj x)) d ≫ Q.toFunctor.map
            (μᵣ F.toFunctor _ d ≫ F.toFunctor.map (μᵣ P.toFunctor x d))) ≫
              Q.toFunctor.map (t.app (P.toFunctor.obj (x ⊙ᵣ d))) =
          Q.toFunctor.map (t.app (P.toFunctor.obj x)) ⊵ᵣ d ≫
            μᵣ Q.toFunctor (G.toFunctor.obj (P.toFunctor.obj x)) d ≫ Q.toFunctor.map
              (μᵣ G.toFunctor _ d ≫ G.toFunctor.map (μᵣ P.toFunctor x d)) := by
        have := θ.right_comm x d
        rw [hθ, hθ] at this
        exact this
      rw [Category.assoc, μᵣ_naturality_left_assoc, ← Functor.map_comp,
        ← Functor.map_comp, cancel_epi] at h
      have h' := Q.toFunctor.map_injective h
      rw [Category.assoc, t.naturality, ← Category.assoc, ← Category.assoc, cancel_mono] at h'
      rw [← cancel_epi (F.toFunctor.map φ.hom ⊵ᵣ d), μᵣ_naturality_left_assoc, t.naturality,
        reassoc_of% h', ← μᵣ_naturality_left, ← MonoidalRightAction.comp_actionHomLeft_assoc,
        ← t.naturality, MonoidalRightAction.comp_actionHomLeft_assoc]
  have : (BimoduleFunctor.conjugate P Q).EssSurj := by
    refine ⟨fun G ↦ ?_⟩
    obtain ⟨P', ⟨a⟩, -⟩ := hP
    obtain ⟨Q', -, ⟨b⟩⟩ := hQ
    let an : P.toFunctor ⋙ P'.toFunctor ≅ 𝟭 M' :=
      ⟨a.hom.toNatTrans, a.inv.toNatTrans, congrArg (fun t ↦ t.toNatTrans) a.hom_inv_id,
        congrArg (fun t ↦ t.toNatTrans) a.inv_hom_id⟩
    let bn : Q'.toFunctor ⋙ Q.toFunctor ≅ 𝟭 N' :=
      ⟨b.hom.toNatTrans, b.inv.toNatTrans, congrArg (fun t ↦ t.toNatTrans) b.hom_inv_id,
        congrArg (fun t ↦ t.toNatTrans) b.inv_hom_id⟩
    let i : ((P.comp ((P'.comp G).comp Q')).comp Q).toFunctor ≅ G.toFunctor :=
      NatIso.ofComponents (fun m ↦ bn.app _ ≪≫ G.toFunctor.mapIso (an.app m)) fun {m m'} f ↦ by
        change Q.toFunctor.map (Q'.toFunctor.map (G.toFunctor.map (P'.toFunctor.map
            (P.toFunctor.map f)))) ≫ bn.hom.app _ ≫ G.toFunctor.map (an.hom.app m') =
          (bn.hom.app _ ≫ G.toFunctor.map (an.hom.app m)) ≫ G.toFunctor.map f
        have hb : Q.toFunctor.map (Q'.toFunctor.map (G.toFunctor.map (P'.toFunctor.map
            (P.toFunctor.map f)))) ≫ bn.hom.app _ =
          bn.hom.app _ ≫ G.toFunctor.map (P'.toFunctor.map (P.toFunctor.map f)) :=
            bn.hom.naturality _
        have ha : P'.toFunctor.map (P.toFunctor.map f) ≫ an.hom.app m' = an.hom.app m ≫ f :=
          an.hom.naturality f
        rw [reassoc_of% hb, ← Functor.map_comp, ha, Functor.map_comp, Category.assoc]
        rfl
    refine ⟨(P'.comp G).comp Q', ⟨BimoduleFunctor.isoOfNatIso i (fun c m ↦ ?_) fun m d ↦ ?_⟩⟩
    · change (μₗ Q.toFunctor c _ ≫ Q.toFunctor.map ((μₗ Q'.toFunctor c _ ≫ Q'.toFunctor.map
            (μₗ G.toFunctor c _ ≫ G.toFunctor.map (μₗ P'.toFunctor c _))) ≫
              Q'.toFunctor.map (G.toFunctor.map (P'.toFunctor.map (μₗ P.toFunctor c m))))) ≫
            bn.hom.app _ ≫ G.toFunctor.map (an.hom.app (c ⊙ₗ m)) =
          c ⊴ₗ (bn.hom.app _ ≫ G.toFunctor.map (an.hom.app m)) ≫ μₗ G.toFunctor c m
      have hb : (μₗ Q.toFunctor c _ ≫ Q.toFunctor.map (μₗ Q'.toFunctor c
            (G.toFunctor.obj (P'.toFunctor.obj (P.toFunctor.obj m))))) ≫ bn.hom.app _ =
          c ⊴ₗ bn.hom.app _ := (b.hom.left_comm c _).trans (Category.comp_id _)
      have ha : (μₗ P'.toFunctor c (P.toFunctor.obj m) ≫ P'.toFunctor.map
            (μₗ P.toFunctor c m)) ≫ an.hom.app _ = c ⊴ₗ an.hom.app m :=
        (a.hom.left_comm c m).trans (Category.comp_id _)
      have hn : ∀ {y y' z : N'} (f : y ⟶ y') (h : y' ⟶ z),
          Q.toFunctor.map (Q'.toFunctor.map f) ≫ bn.hom.app y' ≫ h = bn.hom.app y ≫ f ≫ h :=
        fun f h ↦ (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ h) (bn.hom.naturality f)).trans (Category.assoc _ _ _))
      simp only [Category.assoc, Functor.map_comp] at hb ha ⊢
      rw [hn, hn, hn, reassoc_of% hb, ← Functor.map_comp,
        ← Functor.map_comp, ha, ← μₗ_naturality_right,
        MonoidalLeftAction.actionHomRight_comp_assoc]
      rfl
    · change (μᵣ Q.toFunctor _ d ≫ Q.toFunctor.map ((μᵣ Q'.toFunctor _ d ≫ Q'.toFunctor.map
            (μᵣ G.toFunctor _ d ≫ G.toFunctor.map (μᵣ P'.toFunctor _ d))) ≫
              Q'.toFunctor.map (G.toFunctor.map (P'.toFunctor.map (μᵣ P.toFunctor m d))))) ≫
            bn.hom.app _ ≫ G.toFunctor.map (an.hom.app (m ⊙ᵣ d)) =
          (bn.hom.app _ ≫ G.toFunctor.map (an.hom.app m)) ⊵ᵣ d ≫ μᵣ G.toFunctor m d
      have hb : (μᵣ Q.toFunctor _ d ≫ Q.toFunctor.map (μᵣ Q'.toFunctor
            (G.toFunctor.obj (P'.toFunctor.obj (P.toFunctor.obj m))) d)) ≫ bn.hom.app _ =
          bn.hom.app _ ⊵ᵣ d := (b.hom.right_comm _ d).trans (Category.comp_id _)
      have ha : (μᵣ P'.toFunctor (P.toFunctor.obj m) d ≫ P'.toFunctor.map
            (μᵣ P.toFunctor m d)) ≫ an.hom.app _ = an.hom.app m ⊵ᵣ d :=
        (a.hom.right_comm m d).trans (Category.comp_id _)
      have hn : ∀ {y y' z : N'} (f : y ⟶ y') (h : y' ⟶ z),
          Q.toFunctor.map (Q'.toFunctor.map f) ≫ bn.hom.app y' ≫ h = bn.hom.app y ≫ f ≫ h :=
        fun f h ↦ (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ h) (bn.hom.naturality f)).trans (Category.assoc _ _ _))
      simp only [Category.assoc, Functor.map_comp] at hb ha ⊢
      rw [hn, hn, hn, reassoc_of% hb, ← Functor.map_comp,
        ← Functor.map_comp, ha, ← μᵣ_naturality_left,
        MonoidalRightAction.comp_actionHomLeft_assoc]
      rfl
  exact { }

end Conjugation

namespace FiniteBimoduleCat

variable {k : Type w} [Field k] {S T : FiniteTensorCat.{w, v, u} k}
  (M : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier)

/-- Passing to the codes is an equivalence of categories of bimodule functors. -/
theorem isEquivalence_codeMap (N : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier) :
    (M.codeMap N).IsEquivalence := by
  have := BimoduleFunctor.isEquivalence_restrict (M := M.carrier) (N := N.carrier) S.decode
    T.decode S.isRightExactLinear_decode T.isRightExactLinear_decode
  have := BimoduleFunctor.isEquivalence_conjugate M.isBimoduleEquivalence_decode
    N.isBimoduleEquivalence_encode
  exact Functor.isEquivalence_trans _ _

end FiniteBimoduleCat

end Canon

end
