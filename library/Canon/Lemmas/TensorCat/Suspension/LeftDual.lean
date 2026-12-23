/-
Left duals of module categories.
-/
import Canon.Lemmas.TensorCat.Suspension.RightDual

/-!
# Left duals of module categories

The left dual of `X` is the category of module functors to the regular module category formed
with the reversed braiding, and the proof is the mirror image of that for right duals: exchanging
the two variables of all pairings turns one into the other.

## Main results

* `TensorCat.Suspension.Multi.mirrorBox`: exchange of the outer variables of a triple box.
* `TensorCat.Suspension.Products.exists_leftDual_of_generator`: the left dual.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory MonoidalRightAction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans MonoidalRightAction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

namespace Multi

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {X X' Y Y' Z I T : SemisimpleModuleCat.{v, u} k A}

/-- Exchanging the outer variables of a triple box. -/
def mirrorBox {q : Pairing X Y Z} {Ω : Pairing Z X T} {p : Pairing X Y I} {r : Pairing X I T}
    (e : Ω.box q (leafProbe X) ≅
      (r.box (leafProbe X) p.flip).reindex (ShapeMap.reassoc _ _ _)) :
    (Ω.flip.box (leafProbe X) q.flip).reindex (ShapeMap.reassoc _ _ _) ≅
      r.flip.box p (leafProbe X) :=
  isoMk (NatIso.ofComponents (fun i => appIso e ((i.2, i.1.2), i.1.1)) fun {i i'} f =>
      e.hom.nat.naturality (X := ((i.2, i.1.2), i.1.1)) (Y := ((i'.2, i'.1.2), i'.1.1))
        ((f.2, f.1.2), f.1.1)) fun s i c => by
    rcases s with (s | s) | s
    · refine Eq.trans (congrArg (_ ≫ ·) ?_)
        ((e.hom.comm (.inr ()) ((i.2, i.1.2), i.1.1) c).trans (congrArg (· ≫ _) ?_))
      · rw [reindex_lin, Iso.trans_hom, Functor.mapIso_hom]
        exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _)).symm
      · rw [reindex_lin, Iso.trans_hom, Functor.mapIso_hom]
        refine Eq.trans ?_ ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _)).symm
        exact congrArg (· ≫ _) (congrArg Ω.functor.map (Prod.ext (q.functor.map_id _).symm rfl))
    · refine Eq.trans (congrArg (_ ≫ ·) ?_)
        ((e.hom.comm (.inl (.inr ())) ((i.2, i.1.2), i.1.1) c).trans (congrArg (· ≫ _) ?_))
      · rw [reindex_lin, Iso.trans_hom, Functor.mapIso_hom]
        exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _)).symm
      · rw [reindex_lin, Iso.trans_hom, Functor.mapIso_hom]
        exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _)).symm
    · refine Eq.trans (congrArg (_ ≫ ·) ?_)
        ((e.hom.comm (.inl (.inl ())) ((i.2, i.1.2), i.1.1) c).trans (congrArg (· ≫ _) ?_))
      · rw [reindex_lin, Iso.trans_hom, Functor.mapIso_hom]
        refine Eq.trans ?_ ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _)).symm
        exact congrArg (· ≫ _) (congrArg r.functor.map (Prod.ext rfl (p.functor.map_id _).symm))
      · rw [reindex_lin, Iso.trans_hom, Functor.mapIso_hom]
        exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _)).symm

/-- Pullback along module functors commutes with exchange of the variables. -/
def reindexFlip (q : Pairing X' Y' T) (F : X ⟶ X') (G : Y ⟶ Y') :
    q.flip.reindex ((ShapeMap.ofHom G).prodMap (ShapeMap.ofHom F)) ≅
      (q.reindex ((ShapeMap.ofHom F).prodMap (ShapeMap.ofHom G))).flip :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with s | s <;>
    · refine (Category.id_comp _).trans (Eq.trans ?_
        ((congrArg (_ ≫ ·) (id_actionHomLeft _ _)).trans (Category.comp_id _)).symm)
      rfl

end Multi

variable {k : Type w} [Field k] {A : Type (max u v)} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFiniteAbelian k A]
  [IsSemisimple A] [BraidedCategory A]

namespace Products

variable (P : Products.{w, v, max u v} k A) {X Y : SemisimpleModuleCat.{v, max u v} k A}

/-- The inverse left unitor of the monoidal bicategory is `x ↦ 1 ⊠ x`. -/
def lInvIso : P.monoidalBicategory.lInv X ≅ P.leftInvHom X :=
  let c : P.leftInvHom X ≫ P.leftHom X ≅ 𝟙 X := Multi.isDense_leafProbe.liftIso
    (Multi.pushComp _ _ _ ≪≫ Multi.pushIso (P.leftHom X) (Multi.toHomIso (P.probeLeftUnit X)) ≪≫
      P.leftHomIso X ≪≫ (Multi.pushId _).symm)
  (Bicategory.leftUnitor _).symm ≪≫ whiskerRightIso c.symm (P.monoidalBicategory.lInv X) ≪≫
    Bicategory.associator _ _ _ ≪≫
    whiskerLeftIso (P.leftInvHom X)
      (MonoidalBicategory.modIso P.tensorUnit.leftUnitor.unit X).symm ≪≫
    Bicategory.rightUnitor _

/-- `x ↦ 1 ⊠ x` and then a coevaluation is the slice of the pairing at the image of the unit. -/
def leftInvTensorIso (c : regular k A ⟶ Y) {W : Y.carrier}
    (i : c.functor.obj (𝟙_ A) ≅ W) :
    Multi.pushObj (P.leftInvHom X ≫ P.tensorHom c (𝟙 X)) (Multi.leafProbe X) ≅
      (P.pairing Y X).right W :=
  Multi.pushComp _ _ _ ≪≫
    Multi.pushIso (P.tensorHom c (𝟙 X)) (Multi.toHomIso (P.probeLeftUnit X)) ≪≫
    Multi.pushRight _ _ _ ≪≫ Multi.rightIso (P.tensorHomIso c (𝟙 X)) (𝟙_ A) ≪≫
    Multi.rightReindex _ _ _ _ ≪≫ Multi.leafReindexId _ ≪≫
    Multi.isoMk (NatIso.ofComponents (fun x => ((P.pairing Y X).left x).functor.mapIso i)
      fun {x y} f => by
        change (P.pairing Y X).functor.map (X := (_, x)) (Y := (_, y)) (𝟙 _, f) ≫
            (P.pairing Y X).functor.map (X := (_, y)) (Y := (W, y)) (i.hom, 𝟙 y) =
          (P.pairing Y X).functor.map (X := (_, x)) (Y := (W, x)) (i.hom, 𝟙 x) ≫
            (P.pairing Y X).functor.map (X := (W, x)) (Y := (W, y)) (𝟙 W, f)
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm))) fun _ x c => by
      have h := (P.pairing Y X).lin_natural (.inr ()) (i := (_, x)) (i' := (W, x))
        (i.hom, 𝟙 x) c
      exact (congrArg (fun t => (P.pairing Y X).functor.map (X := (_, x ⊙ᵣ c))
        (Y := (W, x ⊙ᵣ c)) (i.hom, t) ≫ _) (id_actionHomLeft c x).symm).trans h

/-- The part of the right cusp path after the coevaluation. -/
abbrev cuspStart (ev : P.obj Y X ⟶ regular k A) : P.obj (P.obj X Y) X ⟶ X :=
  P.assocHom X Y X ≫ P.tensorHom (𝟙 X) ev ≫ P.rightHom X

/-- The right cusp composite of an orbit is a slice. -/
def rightCuspPathIso (ev : P.obj Y X ⟶ regular k A) (W : (P.obj X Y).carrier) :
    P.monoidalBicategory.rightCuspPath ev (orbit (P.obj X Y) W) ≅
      Multi.toHom ((Multi.pushObj (P.cuspStart ev) (P.pairing (P.obj X Y) X)).right W) :=
  whiskerRightIso P.lInvIso _ ≪≫ (Bicategory.associator _ _ _).symm ≪≫
    Multi.isDense_leafProbe.liftIso (Multi.pushComp _ _ _ ≪≫
      Multi.pushIso (P.cuspStart ev) (P.leftInvTensorIso (orbit (P.obj X Y) W) (ρᵣ W)) ≪≫
      Multi.pushRight _ _ _ ≪≫ (Multi.toHomIso _).symm)

/-- The trilinear functor under the right cusp path. -/
def cuspStartBox (ev : P.obj Y X ⟶ regular k A) {q : Pairing Y X (regular k A)}
    (i : Multi.pushObj ev (P.pairing Y X) ≅ q) :
    (Multi.pushObj (P.cuspStart ev) (P.pairing (P.obj X Y) X)).box
        (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y)) (Multi.leafProbe X) ≅
      ((rightAct X).box (Multi.leafProbe X) q).reindex (ShapeMap.reassoc _ _ _) :=
  (Multi.pushBox _ _ _ _).symm ≪≫ Multi.pushComp _ _ _ ≪≫
    Multi.pushIso _ (P.assocHomIso X Y X) ≪≫ Multi.pushReindex _ _ _ ≪≫
    Multi.reindexIso _ (Multi.pushComp _ _ _ ≪≫
      Multi.pushIso (P.rightHom X) (P.tensorBox (𝟙 X) ev (Multi.pushId (Multi.leafProbe X))
        (Multi.pushBox _ _ _ _ ≪≫ Multi.boxIso i _ _ ≪≫ Multi.boxLeaf q)) ≪≫
      Multi.pushBox _ _ _ _ ≪≫
      Multi.boxIso (rightActIso ((P.isUniversal X _).crossed.pushObj (P.rightHom X))
        ((Multi.pushLeft _ _ _).symm ≪≫ P.rightHomIso X)) (Multi.leafProbe X) q)

/-- **A left dual of a module category with a generator.** -/
theorem exists_leftDual_of_generator {x₀ : X.carrier} (hx : IsGenerator x₀)
    (hs : Linear.IsFiniteSemisimple k (X ⟶ regular k A))
    (hX : Linear.IsFiniteSemisimple k (X ⟶ X)) (ha : ∀ g : regular k A ⟶ X, HasAdjoints g) :
    ∃ D : P.monoidalBicategory.DualPair, D.right = X := by
  let Y' : SemisimpleModuleCat.{v, max u v} k A :=
    letI := reverseBraiding A
    HomAt.module X (regular k A) x₀ hx hs
  let eval' : Pairing X Y' (regular k A) :=
    letI := reverseBraiding A
    HomAt.eval hx hs
  have hc : eval'.flip.Crossed :=
    letI := reverseBraiding A
    (HomAt.eval_crossed (X := X) (T := regular k A) hx hs).flip
  obtain ⟨ev, ⟨i⟩⟩ := (P.isUniversal Y' X).lifts eval'.flip hc
  let Ω := Multi.pushObj (P.cuspStart ev) (P.pairing (P.obj X Y') X)
  have e := Multi.mirrorBox (P.cuspStartBox ev i)
  have hW : ∃ W : (P.obj X Y').carrier, Nonempty (Multi.toHom (Ω.right W) ≅ 𝟙 X) := by
    obtain ⟨W, ⟨eW⟩⟩ := letI := reverseBraiding A
      exists_slice_iso_id e hX ha
    refine ⟨W, ⟨Multi.toHomMapIso ?_ ≪≫ eW⟩⟩
    exact Multi.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s x c => by
        change 𝟙 _ ≫ (Ω.lin (.inr ()) (W, x) c).hom = (Ω.lin (.inr ()) (W, x) c).hom ≫ 𝟙 _ ⊵ᵣ c
        simp
  obtain ⟨W, ⟨eW⟩⟩ := hW
  let β := P.rightCuspPathIso ev W ≪≫ eW
  obtain ⟨α⟩ := P.monoidalBicategory.nonempty_leftCusp_iso ev (orbit _ W)
    P.monoidalBicategory.unitorComparison β fun G ⟨j⟩ => by
      have e' : eval'.reindex ((ShapeMap.ofHom (𝟙 X)).prodMap (ShapeMap.ofHom G)) ≅ eval' :=
        (Multi.flipFlip _).symm ≪≫
          Multi.flipIso ((Multi.reindexFlip eval' (𝟙 X) G).symm ≪≫
            (Multi.reindexIso _ i.symm ≪≫ (Multi.pushReindex _ _ _).symm ≪≫
              Multi.pushIso ev (P.tensorHomIso G (𝟙 X)).symm ≪≫ (Multi.pushComp _ _ _).symm ≪≫
              ((P.pairing Y' X).restrict (regular k A)).mapIso j ≪≫ i)) ≪≫
          Multi.flipFlip eval'
      exact letI := reverseBraiding A
        HomAt.nonempty_iso_id G e'
  exact ⟨⟨Y', X, ev, orbit _ W, α, β⟩, rfl⟩

end Products

end TensorCat.Suspension

end
