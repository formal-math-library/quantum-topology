import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.UniverseLift
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ExternalExact
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.PairExtension

/-!
# Deligne products on small models

A functor of pairs of small categories which corresponds under linear equivalences to a Deligne
product of large ones is a Deligne product.

See more: Deligne, *Catégories tannakiennes*, Section 5.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k]
  {A B X : Type (w + 1)} [Category.{w} A] [Abelian A] [Linear k A] [Category.{w} B] [Abelian B]
  [Linear k B] [Category.{w} X] [Abelian X] [Linear k X]
  {A' B' X' : Type w} [Category.{w} A'] [Abelian A'] [Linear k A'] [Category.{w} B'] [Abelian B']
  [Linear k B'] [Category.{w} X'] [Abelian X'] [Linear k X']

/-- A functor of pairs of small categories corresponding under linear equivalences to a Deligne
product is a Deligne product. -/
theorem IsDeligneProduct.of_equivalence {p : A × B ⥤ X}
    (hp : IsDeligneProduct k (Functor.curry.obj p)) {p' : A' × B' ⥤ X'}
    (a : A' ≌ A) (b : B' ≌ B) (t : X' ≌ X) [a.functor.Additive] [a.functor.Linear k]
    [b.functor.Additive] [b.functor.Linear k] [t.functor.Additive] [t.functor.Linear k]
    (i : p' ⋙ t.functor ≅ a.functor.prod b.functor ⋙ p) :
    IsDeligneProduct k (Functor.curry.obj p') := by
  have ha : IsRightExactLinear k a.functor := ⟨inferInstance, inferInstance, inferInstance⟩
  have hb : IsRightExactLinear k b.functor := ⟨inferInstance, inferInstance, inferInstance⟩
  have ha' : IsRightExactLinear k a.inverse := ⟨inferInstance, inferInstance, inferInstance⟩
  have hb' : IsRightExactLinear k b.inverse := ⟨inferInstance, inferInstance, inferInstance⟩
  have ht : IsRightExactLinear k t.functor := ⟨inferInstance, inferInstance, inferInstance⟩
  have ht' : IsRightExactLinear k t.inverse := ⟨inferInstance, inferInstance, inferInstance⟩
  let e : A' × B' ≌ A × B := Equivalence.prod a b
  let i' : p' ≅ a.functor.prod b.functor ⋙ p ⋙ t.inverse :=
    (Functor.rightUnitor p').symm ≪≫ Functor.isoWhiskerLeft p' t.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i t.inverse ≪≫
        Functor.associator _ _ _
  refine ⟨⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun L _ _ _ F hF ↦ ?_, fun L _ _ _ G G' hG hG' ↦ ?_⟩
  · exact ((hb.comp (hp.isRightExactBilinear.rightExactLinear_left (a.functor.obj x))).comp
      ht').of_iso (NatIso.ofComponents (fun y ↦ (i'.app (x, y)).symm) fun g ↦ by
        simpa using i'.inv.naturality (Prod.mkHom (𝟙 x) g))
  · exact ((ha.comp (hp.isRightExactBilinear.rightExactLinear_right (b.functor.obj y))).comp
      ht').of_iso (NatIso.ofComponents (fun x ↦ (i'.app (x, y)).symm) fun f ↦ by
        simpa using i'.inv.naturality (Prod.mkHom f (𝟙 y)))
  · let up := UniverseLift.up.{w + 1, w} L
    let down := UniverseLift.downFunctor.{w + 1, w} L
    let q : A × B ⥤ UniverseLift.{w + 1, w} L :=
      a.inverse.prod b.inverse ⋙ Functor.uncurry.obj F ⋙ up
    have hu : IsRightExactLinear k up := UniverseLift.isRightExactLinear_up L k
    have hd : IsRightExactLinear k down :=
      have : down.Linear k := { map_smul := fun _ _ ↦ rfl }
      ⟨inferInstance, inferInstance, inferInstance⟩
    have hq : IsRightExactBilinear k (Functor.curry.obj q) :=
      ⟨fun x ↦ ((hb'.comp (hF.rightExactLinear_left (a.inverse.obj x))).comp hu).of_iso
          (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun g ↦ by simp [q]) :
            (b.inverse ⋙ F.obj (a.inverse.obj x)) ⋙ up ≅ (Functor.curry.obj q).obj x),
        fun y ↦ ((ha'.comp (hF.rightExactLinear_right (b.inverse.obj y))).comp hu).of_iso
          (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun g ↦ by simp [q]) :
            (a.inverse ⋙ F.flip.obj (b.inverse.obj y)) ⋙ up ≅ (Functor.curry.obj q).flip.obj y)⟩
    obtain ⟨G, hG, ⟨j⟩⟩ := hp.exists_extension_pair hq
    let j' : p' ⋙ t.functor ⋙ G ⋙ down ≅ Functor.uncurry.obj F :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i (G ⋙ down) ≪≫
        Functor.associator e.functor p (G ⋙ down) ≪≫
          Functor.isoWhiskerLeft e.functor
            ((Functor.associator p G down).symm ≪≫ Functor.isoWhiskerRight j down) ≪≫
          Functor.isoWhiskerRight e.unitIso.symm (Functor.uncurry.obj F) ≪≫
            Functor.leftUnitor _
    exact ⟨t.functor ⋙ G ⋙ down, ht.comp (hG.comp hd),
      ⟨NatIso.ofComponents (fun x ↦ NatIso.ofComponents (fun y ↦ j'.app (x, y))
          fun g ↦ by simpa using j'.hom.naturality (Prod.mkHom (𝟙 x) g))
        fun {x x'} f ↦ NatTrans.ext (funext fun y ↦ by
          simpa using j'.hom.naturality (Prod.mkHom f (𝟙 y)))⟩⟩
  · let up := UniverseLift.up.{w + 1, w} L
    let E : ∀ K : X' ⥤ L, X ⥤ UniverseLift.{w + 1, w} L := fun K ↦ t.inverse ⋙ K ⋙ up
    have hE : ∀ {K : X' ⥤ L}, IsRightExactLinear k K → IsRightExactLinear k (E K) := fun hK ↦
      ht'.comp (hK.comp (UniverseLift.isRightExactLinear_up L k))
    let ex : ∀ η : G ⟶ G', E G ⟶ E G' := fun η ↦
      Functor.whiskerLeft t.inverse (Functor.whiskerRight η up)
    let j : ∀ K : X' ⥤ L, p' ⋙ K ⋙ up ≅ e.functor ⋙ p ⋙ E K := fun K ↦
      Functor.isoWhiskerLeft p' (Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerLeft p' (Functor.isoWhiskerRight t.unitIso (K ⋙ up)) ≪≫
          (Functor.associator p' t.functor (E K)).symm ≪≫ Functor.isoWhiskerRight i (E K) ≪≫
            Functor.associator e.functor p (E K)
    have key : ∀ (η : G ⟶ G') (z : A' × B'), (ex η).app (p.obj (e.functor.obj z)) =
        (j G).inv.app z ≫ up.map (η.app (p'.obj z)) ≫ (j G').hom.app z := fun η z ↦ by
      simp [ex, j, E]
      erw [Category.comp_id]
      simp only [← Functor.map_comp]
      refine congrArg up.map ?_
      rw [← G.map_comp_assoc, η.naturality_assoc]
      simp [← Functor.map_comp]
      rfl
    refine ⟨fun η η' h ↦ ?_, fun θ ↦ ?_⟩
    · have hz : ∀ z, η.app (p'.obj z) = η'.app (p'.obj z) := fun z ↦
        congr_app (congr_app h z.1) z.2
      have hp' : Functor.whiskerLeft p (ex η) = Functor.whiskerLeft p (ex η') :=
        (e.congrLeft (E := UniverseLift.{w + 1, w} L)).inverse.map_injective
          (NatTrans.ext (funext fun z ↦ by
            change (ex η).app _ = (ex η').app _
            rw [key, key, hz]))
      have hex : ex η = ex η' := hp.natTrans_ext_pair (hE hG) (hE hG') (congr_app hp')
      exact ((Functor.whiskeringRight X' L _).obj up).map_injective
        ((t.congrLeft (E := UniverseLift.{w + 1, w} L)).functor.map_injective hex)
    · let θ' : p' ⋙ G ⋙ up ⟶ p' ⋙ G' ⋙ up :=
        { app := fun z ↦ up.map ((θ.app z.1).app z.2)
          naturality := fun z z' f ↦ by
            have h₁ := congr_app (θ.naturality f.1) z.2
            have h₂ := (θ.app z'.1).naturality f.2
            have hf : f = Prod.mkHom f.1 (𝟙 z.2) ≫ Prod.mkHom (𝟙 z'.1) f.2 :=
              Prod.ext (Category.comp_id f.1).symm (Category.id_comp f.2).symm
            dsimp at h₁ h₂
            change up.map (G.map (p'.map f)) ≫ _ = _ ≫ up.map (G'.map (p'.map f))
            rw [← Functor.map_comp, ← Functor.map_comp]
            refine congrArg up.map ?_
            rw [hf]
            simp only [Functor.map_comp, Category.assoc]
            erw [h₂, reassoc_of% h₁] }
      obtain ⟨τ, hτ⟩ := (e.congrLeft (E := UniverseLift.{w + 1, w} L)).inverse.map_surjective
        ((j G).inv ≫ θ' ≫ (j G').hom)
      obtain ⟨α, hα⟩ := hp.exists_natTrans_pair (hE hG) (hE hG') τ
      obtain ⟨β, rfl⟩ := (t.congrLeft (E := UniverseLift.{w + 1, w} L)).functor.map_surjective α
      obtain ⟨η, rfl⟩ := ((Functor.whiskeringRight X' L _).obj up).map_surjective β
      refine ⟨η, NatTrans.ext (funext fun x ↦ NatTrans.ext (funext fun y ↦ up.map_injective ?_))⟩
      have hk := (key η (x, y)).symm.trans ((hα _).trans (congr_app hτ (x, y)))
      exact (cancel_mono ((j G').hom.app (x, y))).mp ((cancel_epi ((j G).inv.app (x, y))).mp hk)

end Canon

end
