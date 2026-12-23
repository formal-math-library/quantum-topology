/-
Monoidal natural isomorphisms on the category of framed tangles from an isomorphism at a strand.
-/
import Canon.Lemmas.Tangle.Ribbon.UpStrand

/-!
# Natural isomorphisms on framed tangles from an isomorphism at a strand

An isomorphism between the values of two braided monoidal functors on the category of framed
tangles at a one-letter word that commutes with the values of the full turn is the component of
exactly one monoidal natural isomorphism between the functors.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v u

namespace Published3

open TangleB TangleB.FT TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The case in which the values at the word are equal and the isomorphism is this equality. -/
theorem existsUnique_natIso_of_eq (s : Bool) (F G : FT ⥤ C) [F.Braided] [G.Braided]
    (e : F.obj (of [s]) = G.obj (of [s]))
    (he : F.map (FT.twist.hom.app (of [s])) ≫ eqToHom e =
      eqToHom e ≫ G.map (FT.twist.hom.app (of [s]))) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ α.hom.app (of [s]) = eqToHom e := by
  have h : RibbonCat.twist.hom.app (pt s) = proj.map (Diag.curlR true s) := by
    rw [RibbonCat.twist_hom_app, twistApp_pt]
    rfl
  have he' : (classFunctor ⋙ F).map (proj.map (Diag.curlR true s)) ≫ eqToHom e =
      eqToHom e ≫ (classFunctor ⋙ G).map (proj.map (Diag.curlR true s)) := by
    rw [← h]
    exact (congrArg (F.map · ≫ eqToHom e) (preservesTwist_classFunctor (pt s))).trans
      (he.trans (congrArg (eqToHom e ≫ G.map ·) (preservesTwist_classFunctor (pt s)).symm))
  have key : ∃! α : classFunctor ⋙ F ≅ classFunctor ⋙ G, NatTrans.IsMonoidal α.hom ∧
      α.hom.app (pt s) = eqToHom e := by
    cases s
    · exact existsUnique_monoidal_natIso_up e
        (fun s t => by rw [← braiding_pt_pt]; exact Functor.map_braiding (classFunctor ⋙ F) _ _)
        (fun s t => by rw [← braiding_pt_pt]; exact Functor.map_braiding (classFunctor ⋙ G) _ _) he'
    · exact existsUnique_monoidal_natIso_of_braided _ _ e he'
  obtain ⟨α, ⟨hαm, hα1⟩, hαu⟩ := key
  have hε : ∀ (H : FT ⥤ C) [H.Monoidal], ε (classFunctor ⋙ H) = ε H := fun H _ => by
    rw [Functor.LaxMonoidal.comp_ε]
    exact (congrArg (ε H ≫ ·) (H.map_id _)).trans (Category.comp_id _)
  have hμ : ∀ (H : FT ⥤ C) [H.Monoidal] (u v : RibbonCat), μ (classFunctor ⋙ H) u v =
      μ H (classFunctor.obj u) (classFunctor.obj v) := fun H _ u v => by
    rw [Functor.LaxMonoidal.comp_μ]
    exact (congrArg (μ H _ _ ≫ ·) (H.map_id _)).trans (Category.comp_id _)
  refine ⟨descIso α, ⟨⟨?_, fun u v => ?_⟩, hα1⟩, fun β hβ => ?_⟩
  · have h := hαm.unit
    rw [hε F, hε G] at h
    exact h
  · have h := hαm.tensor (ofList u) (ofList v)
    rw [hμ F, hμ G] at h
    exact h
  · obtain ⟨hβm, hβ1⟩ := hβ
    have hβ' : Functor.isoWhiskerLeft classFunctor β = α :=
      hαu _ ⟨inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft classFunctor β.hom)), hβ1⟩
    ext v
    exact congrArg (fun γ : classFunctor ⋙ F ≅ classFunctor ⋙ G => γ.hom.app (ofList v)) hβ'

/-- An isomorphism between the values of two braided monoidal functors on the category of framed
tangles at a one-letter word, which commutes with the values of the full turn, is the component of
exactly one monoidal natural isomorphism between the functors. -/
theorem existsUnique_natIso (s : Bool) (F G : FT ⥤ C) [F.Braided] [G.Braided]
    (u : F.obj (of [s]) ≅ G.obj (of [s]))
    (hu : F.map (FT.twist.hom.app (of [s])) ≫ u.hom =
      u.hom ≫ G.map (FT.twist.hom.app (of [s]))) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ α.hom.app (of [s]) = u.hom := by
  classical
  let obj' : FT → C := fun w => if w = of [s] then F.obj (of [s]) else G.obj w
  let e' : ∀ w : FT, G.obj w ≅ obj' w := fun w =>
    if hw : w = of [s] then eqToIso (by rw [hw]) ≪≫ u.symm ≪≫ eqToIso (if_pos hw).symm
    else eqToIso (if_neg hw).symm
  let i : G ≅ G.copyObj obj' e' := G.isoCopyObj obj' e'
  let : (G.copyObj obj' e').Monoidal := Functor.Monoidal.transport i
  have : NatTrans.IsMonoidal i.hom := Functor.Monoidal.natTransIsMonoidal_of_transport i
  let : (G.copyObj obj' e').Braided := { braided := (Functor.LaxBraided.ofNatIso i).braided }
  have hobj : F.obj (of [s]) = (G.copyObj obj' e').obj (of [s]) := (if_pos rfl).symm
  have hi : i.hom.app (of [s]) = u.inv ≫ eqToHom hobj := by
    change (e' (of [s])).hom = _
    simp only [e', dif_pos, eqToIso_refl, Iso.refl_trans, Iso.trans_hom, Iso.symm_hom,
      eqToIso.hom]
    rfl
  have hi' : eqToHom hobj = u.hom ≫ i.hom.app (of [s]) := by rw [hi, Iso.hom_inv_id_assoc]
  obtain ⟨α, ⟨hα, hα1⟩, hαu⟩ := existsUnique_natIso_of_eq s F (G.copyObj obj' e') hobj (by
    rw [hi', ← Category.assoc, hu, Category.assoc, Category.assoc]
    exact congrArg (u.hom ≫ ·) (i.hom.naturality (FT.twist.hom.app (of [s]))))
  refine ⟨α ≪≫ i.symm, ⟨?_, ?_⟩, fun β hβ => ?_⟩
  · exact inferInstanceAs (NatTrans.IsMonoidal (α.hom ≫ i.inv))
  · change α.hom.app (of [s]) ≫ i.inv.app (of [s]) = u.hom
    rw [hα1, hi', Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  · obtain ⟨hβ, hβ1⟩ := hβ
    have h := hαu (β ≪≫ i) ⟨inferInstanceAs (NatTrans.IsMonoidal (β.hom ≫ i.hom)), by
      change β.hom.app (of [s]) ≫ i.hom.app (of [s]) = eqToHom hobj
      rw [hβ1, hi']⟩
    rw [← h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end Published3
