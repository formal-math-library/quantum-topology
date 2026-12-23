/-
Carrying functors to Drinfeld centres along monoidal functors: composition and inversion.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.SurfaceDefects.Defect
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Carrying functors to centres along monoidal functors

* `TensorCat.IsCarriedAlong.refl`, `TensorCat.IsCarriedAlong.trans`: the relation holds for the
  identity and composes.
* `TensorCat.IsCarriedAlong.inverse`: it inverts along a monoidal equivalence.
* `TensorCat.SurfaceDefect.isEquivalent_equivalence`: equivalence of surface defects is an
  equivalence relation.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open DrinfeldCenter (halfBraiding forget)

universe w v u u₁ u₂ u₃ u₄

namespace IsCarriedAlong

variable {X : Type u₁} [Category.{v} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v} W] [MonoidalCategory W]
  {W' : Type u₃} [Category.{v} W'] [MonoidalCategory W']
  {W'' : Type u₄} [Category.{v} W''] [MonoidalCategory W'']
  {F : X ⥤ DrinfeldCenter W} [F.Monoidal] {G : X ⥤ DrinfeldCenter W'} [G.Monoidal]
  {H : X ⥤ DrinfeldCenter W''} [H.Monoidal]

/-- The identity carries a functor to itself. -/
theorem refl (F : X ⥤ DrinfeldCenter W) [F.Monoidal] : IsCarriedAlong F (𝟭 W) F :=
  ⟨Functor.isoWhiskerLeft F (Functor.rightUnitor (forget W)),
    (inferInstance : NatTrans.IsMonoidal (Functor.whiskerLeft F (forget W).rightUnitor.hom)),
    fun x U => by simp⟩

variable {E : W ⥤ W'} [E.Monoidal] {E' : W' ⥤ W''} [E'.Monoidal]

omit [MonoidalCategory X] [F.Monoidal] [G.Monoidal] in
/-- The compatibility with the half-braidings of a composite. -/
theorem comm_comp (e : F ⋙ forget W ⋙ E ≅ G ⋙ forget W') {x : X} {U : W}
    (he : e.hom.app x ▷ E.obj U ≫ (halfBraiding (G.obj x) (E.obj U)).hom =
      μ E ((forget W).obj (F.obj x)) U ≫ E.map (halfBraiding (F.obj x) U).hom ≫
        δ E U ((forget W).obj (F.obj x)) ≫ E.obj U ◁ e.hom.app x) :
    E'.map (e.hom.app x) ▷ E'.obj (E.obj U) ≫
        μ E' ((forget W').obj (G.obj x)) (E.obj U) ≫
          E'.map (halfBraiding (G.obj x) (E.obj U)).hom ≫
            δ E' (E.obj U) ((forget W').obj (G.obj x)) =
      μ (E ⋙ E') ((forget W).obj (F.obj x)) U ≫ (E ⋙ E').map (halfBraiding (F.obj x) U).hom ≫
        δ (E ⋙ E') U ((forget W).obj (F.obj x)) ≫ E'.obj (E.obj U) ◁ E'.map (e.hom.app x) := by
  dsimp only [Functor.comp_obj] at he ⊢
  rw [μ_natural_left_assoc, ← Functor.map_comp_assoc]
  refine (congrArg (fun t => μ E' _ _ ≫ E'.map t ≫ δ E' _ _) he).trans ?_
  simp [δ_natural_right]

/-- Carrying composes. -/
theorem trans (h : IsCarriedAlong F E G) (h' : IsCarriedAlong G E' H) :
    IsCarriedAlong F (E ⋙ E') H := by
  obtain ⟨e, he, hc⟩ := h
  obtain ⟨e', he', hc'⟩ := h'
  refine ⟨Functor.isoWhiskerLeft F (Functor.associator (forget W) E E').symm ≪≫
    (Functor.associator F (forget W ⋙ E) E').symm ≪≫ Functor.isoWhiskerRight e E' ≪≫
    Functor.associator G (forget W') E' ≪≫ e',
    (inferInstance : NatTrans.IsMonoidal
      (Functor.whiskerLeft F (Functor.associator (forget W) E E').inv ≫
        (Functor.associator F (forget W ⋙ E) E').inv ≫
          Functor.whiskerRight e.hom E' ≫ (Functor.associator G (forget W') E').hom ≫ e'.hom)),
    fun x U => ?_⟩
  have h₁ := comm_comp (E' := E') e (hc x U)
  have h₂ := hc' x (E.obj U)
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Category.id_comp, Functor.comp_obj, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [h₂, reassoc_of% h₁]
  rfl

omit [F.Monoidal] in
/-- Carrying cancels on the left along an essentially surjective functor. -/
theorem of_comp [E.EssSurj] (e : F ⋙ forget W ⋙ E ≅ G ⋙ forget W')
    (hc : ∀ (x : X) (U : W),
      e.hom.app x ▷ E.obj U ≫ (halfBraiding (G.obj x) (E.obj U)).hom =
        μ E ((forget W).obj (F.obj x)) U ≫ E.map (halfBraiding (F.obj x) U).hom ≫
          δ E U ((forget W).obj (F.obj x)) ≫ E.obj U ◁ e.hom.app x)
    (e' : G ⋙ forget W' ⋙ E' ≅ H ⋙ forget W'') (he' : NatTrans.IsMonoidal e'.hom)
    (hcomp : ∀ (x : X) (U : W),
      (E'.map (e.hom.app x) ≫ e'.hom.app x) ▷ E'.obj (E.obj U) ≫
          (halfBraiding (H.obj x) (E'.obj (E.obj U))).hom =
        μ (E ⋙ E') ((forget W).obj (F.obj x)) U ≫ (E ⋙ E').map (halfBraiding (F.obj x) U).hom ≫
          δ (E ⋙ E') U ((forget W).obj (F.obj x)) ≫
            E'.obj (E.obj U) ◁ (E'.map (e.hom.app x) ≫ e'.hom.app x)) :
    IsCarriedAlong G E' H := by
  refine ⟨e', he', fun x V => ?_⟩
  let U := E.objPreimage V
  let i := E.objObjPreimageIso V
  have h₁ := comm_comp (E' := E') e (hc x U)
  have h₂ := hcomp x U
  simp only [Functor.comp_map] at h₁ h₂
  rw [MonoidalCategory.whiskerLeft_comp, ← reassoc_of% h₁, comp_whiskerRight, Category.assoc,
    cancel_epi] at h₂
  rw [← cancel_epi ((E'.obj ((forget W').obj (G.obj x))) ◁ E'.map i.hom)]
  rw [whisker_exchange_assoc]
  refine (congrArg (e'.hom.app x ▷ _ ≫ ·)
    (DrinfeldCenter.halfBraiding_naturality (H.obj x) (E'.map i.hom))).trans ?_
  rw [reassoc_of% h₂, μ_natural_right_assoc, ← Functor.map_comp_assoc,
    DrinfeldCenter.halfBraiding_naturality, Functor.map_comp_assoc, ← δ_natural_left_assoc,
    whisker_exchange]

/-- Carrying inverts along a monoidal equivalence. -/
theorem inverse (ε : W ≌ W') [ε.functor.Monoidal] [ε.inverse.Monoidal] [ε.IsMonoidal]
    (h : IsCarriedAlong F ε.functor G) : IsCarriedAlong G ε.inverse F := by
  obtain ⟨e, he, hc⟩ := h
  have : NatTrans.IsMonoidal ε.unitIso.hom := (inferInstance : NatTrans.IsMonoidal ε.unit)
  let p : F ⋙ (forget W ⋙ ε.functor) ⋙ ε.inverse ≅ F ⋙ forget W :=
    Functor.isoWhiskerLeft F (Functor.associator (forget W) ε.functor ε.inverse ≪≫
      Functor.isoWhiskerLeft (forget W) ε.unitIso.symm ≪≫ (forget W).rightUnitor)
  have : NatTrans.IsMonoidal p.hom := (inferInstance : NatTrans.IsMonoidal
    (Functor.whiskerLeft F ((Functor.associator (forget W) ε.functor ε.inverse).hom ≫
      Functor.whiskerLeft (forget W) ε.unitIso.inv ≫ (forget W).rightUnitor.hom)))
  refine of_comp (E := ε.functor) (E' := ε.inverse) e hc
    ((Functor.associator G (forget W') ε.inverse).symm ≪≫
      Functor.isoWhiskerRight e.symm ε.inverse ≪≫
        Functor.associator F (forget W ⋙ ε.functor) ε.inverse ≪≫ p)
    (inferInstance : NatTrans.IsMonoidal ((Functor.associator G (forget W') ε.inverse).inv ≫
      Functor.whiskerRight e.inv ε.inverse ≫
        (Functor.associator F (forget W ⋙ ε.functor) ε.inverse).hom ≫ p.hom)) fun x U => ?_
  let a := (forget W).obj (F.obj x)
  let T := ε.functor ⋙ ε.inverse
  let η : 𝟭 W ≅ T := ε.unitIso
  have h0 : ε.inverse.map (e.hom.app x) ≫ ((Functor.associator G (forget W') ε.inverse).symm ≪≫
      Functor.isoWhiskerRight e.symm ε.inverse ≪≫
        Functor.associator F (forget W ⋙ ε.functor) ε.inverse ≪≫ p).hom.app x =
      η.inv.app a := by
    simp [p, η, a, ← Functor.map_comp_assoc]
  rw [h0]
  change η.inv.app a ▷ T.obj U ≫ (halfBraiding (F.obj x) (T.obj U)).hom =
    μ T a U ≫ T.map (halfBraiding (F.obj x) U).hom ≫ δ T U a ≫ T.obj U ◁ η.inv.app a
  have : NatTrans.IsMonoidal η.inv := (inferInstance : NatTrans.IsMonoidal ε.unitIso.inv)
  have k1 : μ T a U ≫ η.inv.app (a ⊗ U) = η.inv.app a ▷ T.obj U ≫ a ◁ η.inv.app U := by
    have := NatTrans.IsMonoidal.tensor (τ := η.inv) a U
    simp only [Functor.id_obj, Functor.LaxMonoidal.id_μ, Category.comp_id,
      MonoidalCategory.tensorHom_def] at this
    exact this
  have k2 : η.hom.app (U ⊗ a) ≫ δ T U a ≫ T.obj U ◁ η.inv.app a = η.hom.app U ▷ a := by
    have h2 := NatTrans.IsMonoidal.tensor (τ := η.hom) U a
    simp only [Functor.id_obj, Functor.LaxMonoidal.id_μ, Category.id_comp,
      MonoidalCategory.tensorHom_def, Category.assoc] at h2
    rw [h2, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app]
    exact (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)
  have hn' : T.map (halfBraiding (F.obj x) U).hom =
      η.inv.app (a ⊗ U) ≫ (halfBraiding (F.obj x) U).hom ≫ η.hom.app (U ⊗ a) :=
    (NatIso.naturality_1 η (halfBraiding (F.obj x) U).hom).symm
  rw [hn', Category.assoc, Category.assoc, k2, reassoc_of% k1]
  refine congrArg (η.inv.app a ▷ T.obj U ≫ ·) ?_
  rw [← Category.assoc, DrinfeldCenter.halfBraiding_naturality, Category.assoc, ←
    comp_whiskerRight, Iso.inv_hom_id_app, id_whiskerRight]
  exact (Category.comp_id _).symm

end IsCarriedAlong

namespace SurfaceDefect

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

theorem IsEquivalent.refl (S : SurfaceDefect.{w, v, u} k C D) : S.IsEquivalent S :=
  ⟨𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance,
    IsCarriedAlong.refl S.functor⟩

theorem IsEquivalent.trans {S T U : SurfaceDefect.{w, v, u} k C D} (h : S.IsEquivalent T)
    (h' : T.IsEquivalent U) : S.IsEquivalent U := by
  obtain ⟨E, _, _, hE, hEl, hc⟩ := h
  obtain ⟨E', _, _, hE', hEl', hc'⟩ := h'
  exact ⟨E ⋙ E', inferInstance, inferInstance, Functor.isEquivalence_trans E E', inferInstance,
    hc.trans hc'⟩

theorem IsEquivalent.symm {S T : SurfaceDefect.{w, v, u} k C D} (h : S.IsEquivalent T) :
    T.IsEquivalent S := by
  obtain ⟨E, _, _, hE, hEl, hc⟩ := h
  let ε := E.asEquivalence
  let _ : ε.functor.Monoidal := ‹E.Monoidal›
  have : ε.functor.Additive := ‹E.Additive›
  have : ε.functor.Linear k := hEl
  let _ := ε.inverseMonoidal
  have := isMonoidal_inverseMonoidal ε
  exact ⟨ε.inverse, inferInstance, ε.inverse_additive, inferInstance, ε.inverseLinear k,
    hc.inverse ε⟩

/-- Equivalence of surface defects is an equivalence relation. -/
theorem isEquivalent_equivalence :
    Equivalence (IsEquivalent : SurfaceDefect.{w, v, u} k C D → _ → Prop) :=
  ⟨IsEquivalent.refl, IsEquivalent.symm, IsEquivalent.trans⟩

end SurfaceDefect

end TensorCat
