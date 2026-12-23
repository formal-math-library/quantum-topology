/-
The unitors of products of module categories on boxes with a marked factor.
-/
import Canon.Lemmas.TensorCat.Suspension.Pentagonator
import Canon.Lemmas.TensorCat.Suspension.Unitors

/-!
# The unitors on boxes

A box with the factor `1` of the regular module category is the pullback of a box along the map
that inserts this factor.  The unitors send such a box to its other factor, so it is dense when
that factor is.

## Main definitions and results

* `TensorCat.Suspension.ShapeMap.insertLeft`, `TensorCat.Suspension.ShapeMap.insertRight`: a fixed
  argument in front of, or after, the others.
* `TensorCat.Suspension.Products.leftBox`, `TensorCat.Suspension.Products.rightBox`: the unitors
  on boxes with a marked factor.
* `TensorCat.Suspension.Products.isDense_oneRightBox`: their density.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Bicategory

open scoped MonoidalRightAction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

section Generic

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

namespace ShapeMap

variable {Sh₀ Sh : ActionShape.{w, v, u} k A}

/-- A fixed argument in front of the others. -/
@[simps, reducible]
def insertLeft (e : Sh₀.I) : ShapeMap Sh (Sh₀.prod Sh) where
  functor := CategoryTheory.Prod.sectR e Sh.I
  var := Sum.inr
  act _ _ _ := Iso.refl _
  act_natural _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  act_naturalA _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  act_assoc s i c c' := act_assoc (ShapeMap.id (Sh₀.prod Sh)) (.inr s) (e, i) c c'
  act_unit _ _ := Category.id_comp _
  map_rel h := Or.inr ⟨h, rfl, rfl⟩

/-- A fixed argument after the others. -/
@[simps, reducible]
def insertRight (e : Sh₀.I) : ShapeMap Sh (Sh.prod Sh₀) where
  functor := CategoryTheory.Prod.sectL Sh.I e
  var := Sum.inl
  act _ _ _ := Iso.refl _
  act_natural _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  act_naturalA _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  act_assoc s i c c' := act_assoc (ShapeMap.id (Sh.prod Sh₀)) (.inl s) (i, e) c c'
  act_unit _ _ := Category.id_comp _
  map_rel h := Or.inl ⟨h, rfl, rfl⟩

end ShapeMap

namespace Multi

variable {Sh : ActionShape.{w, v, u} k A} {P Q T : SemisimpleModuleCat.{v, u} k A}

/-- Conjugation by an isomorphism and then by its inverse does nothing. -/
theorem map_conj_cancel {C D : Type*} [Category C] [Category D] (F G : C ⥤ D) {a b : C}
    {u : a ⟶ b} {u' : b ⟶ a} (h : u ≫ u' = 𝟙 a) (t : F.obj a ⟶ G.obj a) :
    F.map u ≫ (F.map u' ≫ t ≫ G.map u) ≫ G.map u' = t := by
  simp only [Category.assoc, ← Functor.map_comp, h]
  rw [← Functor.map_comp_assoc, h, CategoryTheory.Functor.map_id, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- Density is invariant under isomorphism. -/
theorem IsDense.of_iso {Φ Φ' : Multi Sh P} (h : Φ.IsDense) (e : Φ ≅ Φ') : Φ'.IsDense where
  faithful T := ⟨fun {F G η θ} he => h.hom_ext fun i => by
    have hi : η.1.app (Φ'.functor.obj i) = θ.1.app (Φ'.functor.obj i) :=
      congrArg (fun t : pushObj F Φ' ⟶ pushObj G Φ' => t.nat.app i) he
    rw [← cancel_mono (G.functor.mapIso (appIso e i)).hom]
    exact (η.1.naturality _).symm.trans ((congrArg (_ ≫ ·) hi).trans (θ.1.naturality _))⟩
  full T := ⟨fun {F G} t => ⟨h.lift ((pushIso F e).hom ≫ t ≫ (pushIso G e).inv),
    Multi.hom_ext fun i => by
      change (h.lift _).1.app (Φ'.functor.obj i) = t.nat.app i
      refine (cancel_epi (F.functor.mapIso (appIso e i)).hom).1 ?_
      refine ((h.lift ((pushIso F e).hom ≫ t ≫ (pushIso G e).inv)).1.naturality
        (appIso e i).hom).trans ?_
      rw [IsDense.lift_app]
      change (F.functor.map (e.hom.nat.app i) ≫ t.nat.app i ≫ G.functor.map (e.inv.nat.app i)) ≫
        G.functor.map (e.hom.nat.app i) = _
      exact (Category.assoc _ _ _).trans (congrArg (F.functor.map (e.hom.nat.app i) ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((G.functor.map_comp _ _).symm.trans
          ((congrArg G.functor.map (inv_hom_app e i)).trans (G.functor.map_id _)))).trans
            (Category.comp_id _))))⟩⟩

/-- If the image of `Φ` under an equivalence is dense then so is `Φ`. -/
theorem IsDense.of_push {Φ : Multi Sh P} {l : P ⟶ Q} (hl : Bicategory.IsEquivalence l)
    (h : (pushObj l Φ).IsDense) : Φ.IsDense := by
  obtain ⟨m, ⟨ε⟩, -⟩ := hl
  have hp : ∀ p : P.carrier, ε.hom.1.app p ≫ ε.inv.1.app p = 𝟙 p := fun p =>
    congrArg (fun t : 𝟙 P ⟶ 𝟙 P => t.1.app p) ε.hom_inv_id
  let εApp (p : P.carrier) : p ≅ m.functor.obj (l.functor.obj p) :=
    ⟨ε.hom.1.app p, ε.inv.1.app p, hp p,
      congrArg (fun t : l ≫ m ⟶ l ≫ m => t.1.app p) ε.inv_hom_id⟩
  refine ⟨fun T => ⟨fun {F G η θ} he => ?_⟩, fun T => ⟨fun {F G} t => ?_⟩⟩
  · have hm : m ◁ η = m ◁ θ := h.hom_ext fun i => by
      change η.1.app (m.functor.obj (l.functor.obj (Φ.functor.obj i))) =
        θ.1.app (m.functor.obj (l.functor.obj (Φ.functor.obj i)))
      refine (cancel_epi (F.functor.mapIso (εApp (Φ.functor.obj i))).hom).1 ?_
      exact (η.1.naturality _).trans ((congrArg (· ≫ _)
        (congrArg (fun t : pushObj F Φ ⟶ pushObj G Φ => t.nat.app i) he)).trans
          (θ.1.naturality _).symm)
    refine Subtype.ext (NatTrans.ext (funext fun p => ?_))
    refine (cancel_mono (G.functor.mapIso (εApp p)).hom).1 ?_
    exact (η.1.naturality _).symm.trans ((congrArg (_ ≫ ·)
      (congrArg (fun t : m ≫ F ⟶ m ≫ G => t.1.app (l.functor.obj p)) hm)).trans
        (θ.1.naturality _))
  · let e : pushObj m (pushObj l Φ) ≅ Φ :=
      (pushComp l m Φ).symm ≪≫ (Φ.restrict P).mapIso ε.symm ≪≫ pushId Φ
    let η' := h.lift ((pushComp m F _).hom ≫ (pushIso F e).hom ≫ t ≫ (pushIso G e).inv ≫
      (pushComp m G _).inv)
    refine ⟨(Bicategory.leftUnitor F).inv ≫ ε.hom ▷ F ≫ (Bicategory.associator l m F).hom ≫ l ◁ η' ≫ (Bicategory.associator l m G).inv ≫ ε.inv ▷ G ≫
      (Bicategory.leftUnitor G).hom, Multi.hom_ext fun i => ?_⟩
    change 𝟙 _ ≫ F.functor.map (ε.hom.1.app (Φ.functor.obj i)) ≫ 𝟙 _ ≫
      η'.1.app ((pushObj l Φ).functor.obj i) ≫ 𝟙 _ ≫
        G.functor.map (ε.inv.1.app (Φ.functor.obj i)) ≫ 𝟙 _ = t.nat.app i
    have he : η'.1.app ((pushObj l Φ).functor.obj i) =
        𝟙 _ ≫ F.functor.map (𝟙 _ ≫ ε.inv.1.app (Φ.functor.obj i) ≫ 𝟙 _) ≫ t.nat.app i ≫
          G.functor.map ((𝟙 _ ≫ ε.hom.1.app (Φ.functor.obj i)) ≫ 𝟙 _) ≫ 𝟙 _ :=
      h.lift_app _ i
    rw [he]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    exact map_conj_cancel F.functor G.functor (hp (Φ.functor.obj i)) (t.nat.app i)

end Multi

namespace Multi

variable {Sh₀ Sh₁ Sh₁' : ActionShape.{w, v, u} k A} {T : SemisimpleModuleCat.{v, u} k A}

/-- A fixed first argument commutes with a map of the others. -/
def insertLeftSquare (e : Sh₀.I) (r : ShapeMap Sh₁ Sh₁') (Θ : Multi (Sh₀.prod Sh₁') T) :
    Θ.reindex ((ShapeMap.insertLeft e).comp ((ShapeMap.id Sh₀).prodMap r)) ≅
      Θ.reindex (r.comp (ShapeMap.insertLeft e)) :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    change 𝟙 _ ≫ Θ.functor.map _ ≫ _ = (Θ.functor.map _ ≫ _) ≫ 𝟙 _ ⊵ᵣ c
    rw [id_actionHomLeft, Category.id_comp]
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine congrArg (· ≫ _) (congrArg Θ.functor.map ?_)
    dsimp
    simp

/-- A fixed last argument commutes with a map of the others. -/
def insertRightSquare (e : Sh₀.I) (r : ShapeMap Sh₁ Sh₁') (Θ : Multi (Sh₁'.prod Sh₀) T) :
    Θ.reindex ((ShapeMap.insertRight e).comp (r.prodMap (ShapeMap.id Sh₀))) ≅
      Θ.reindex (r.comp (ShapeMap.insertRight e)) :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    change 𝟙 _ ≫ Θ.functor.map _ ≫ _ = (Θ.functor.map _ ≫ _) ≫ 𝟙 _ ⊵ᵣ c
    rw [id_actionHomLeft, Category.id_comp]
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine congrArg (· ≫ _) (congrArg Θ.functor.map ?_)
    dsimp
    simp

theorem leafReindex_app {Sh : ActionShape.{w, v, u} k A} (Φ : Multi Sh T) (i : Sh.I) :
    (leafReindex Φ).hom.nat.app i = 𝟙 _ := rfl

theorem leafReindex_symm_app {Sh : ActionShape.{w, v, u} k A} (Φ : Multi Sh T) (i : Sh.I) :
    (leafReindex Φ).symm.hom.nat.app i = 𝟙 _ := rfl

theorem reindexComp_symm_app {Sh Sh' Sh'' : ActionShape.{w, v, u} k A} (r : ShapeMap Sh Sh')
    (r' : ShapeMap Sh' Sh'') (Φ : Multi Sh'' T) (i : Sh.I) :
    (reindexComp r r' Φ).symm.hom.nat.app i = 𝟙 _ := rfl

theorem insertLeftSquare_app (e : Sh₀.I) (r : ShapeMap Sh₁ Sh₁') (Θ : Multi (Sh₀.prod Sh₁') T)
    (i : Sh₁.I) : (insertLeftSquare e r Θ).hom.nat.app i = 𝟙 _ := rfl

theorem insertRightSquare_app (e : Sh₀.I) (r : ShapeMap Sh₁ Sh₁') (Θ : Multi (Sh₁'.prod Sh₀) T)
    (i : Sh₁.I) : (insertRightSquare e r Θ).hom.nat.app i = 𝟙 _ := rfl

end Multi

end Generic

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]

namespace Products

variable (P : Products.{w, v, u} k A) (X Y : SemisimpleModuleCat.{v, u} k A)

/-- The box of the identities at a fixed first argument is the slice of the pairing there. -/
def boxesInsertLeft (e : Y.carrier) :
    (P.boxes (Multi.leafProbe Y) (Multi.leafProbe X)).reindex
        (ShapeMap.insertLeft (Sh₀ := ActionShape.leaf Y) e) ≅ (P.pairing Y X).right e :=
  Multi.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s x c => by
    change 𝟙 _ ≫ ((P.pairing Y X).lin (.inr ()) (e, x) c).hom =
      ((P.pairing Y X).functor.map (𝟙 (e, x ⊙ᵣ c)) ≫
        (P.pairing Y X).functor.map (𝟙 (e, x ⊙ᵣ c)) ≫
          ((P.pairing Y X).lin (.inr ()) (e, x) c).hom) ≫ 𝟙 _ ⊵ᵣ c
    rw [CategoryTheory.Functor.map_id]
    simp only [Category.id_comp, Category.comp_id, id_actionHomLeft]

/-- The box of the identities at a fixed second argument is the slice of the pairing there. -/
def boxesInsertRight (e : Y.carrier) :
    (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y)).reindex
        (ShapeMap.insertRight (Sh₀ := ActionShape.leaf Y) e) ≅ (P.pairing X Y).left e :=
  Multi.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s x c => by
    change 𝟙 _ ≫ ((P.pairing X Y).lin (.inl ()) (x, e) c).hom =
      ((P.pairing X Y).functor.map (𝟙 (x ⊙ᵣ c, e)) ≫
        (P.pairing X Y).functor.map (𝟙 (x ⊙ᵣ c, e)) ≫
          ((P.pairing X Y).lin (.inl ()) (x, e) c).hom) ≫ 𝟙 _ ⊵ᵣ c
    rw [CategoryTheory.Functor.map_id]
    simp only [Category.id_comp, Category.comp_id, id_actionHomLeft]

variable [IsFiniteAbelian k A] [IsSemisimple A]

/-- The left unitor sends the pullback of the box of identities to the identity. -/
def leftProbeIso : Multi.pushObj (P.leftHom X)
    ((P.boxes (Multi.leafProbe (regular k A)) (Multi.leafProbe X)).reindex
      (ShapeMap.insertLeft (Sh₀ := ActionShape.leaf (regular k A)) (𝟙_ A))) ≅ Multi.leafProbe X :=
  Multi.pushIso (P.leftHom X) (P.boxesInsertLeft X (regular k A) (𝟙_ A)) ≪≫ P.leftHomIso X

/-- The right unitor sends the pullback of the box of identities to the identity. -/
def rightProbeIso : Multi.pushObj (P.rightHom X)
    ((P.boxes (Multi.leafProbe X) (Multi.leafProbe (regular k A))).reindex
      (ShapeMap.insertRight (Sh₀ := ActionShape.leaf (regular k A)) (𝟙_ A))) ≅ Multi.leafProbe X :=
  Multi.pushIso (P.rightHom X) (P.boxesInsertRight X (regular k A) (𝟙_ A)) ≪≫ P.rightHomIso X

theorem leftProbeIso_app (x : X.carrier) :
    (P.leftProbeIso X).hom.nat.app x = (P.boxLeftOne x).hom := by
  change (P.leftHom X).functor.map (𝟙 _) ≫ (P.boxLeftOne x).hom = _
  exact (congrArg (· ≫ _) ((P.leftHom X).functor.map_id _)).trans (Category.id_comp _)

theorem rightProbeIso_app (x : X.carrier) :
    (P.rightProbeIso X).hom.nat.app x = (P.boxRightOne x).hom := by
  change (P.rightHom X).functor.map (𝟙 _) ≫ (P.boxRightOne x).hom = _
  exact (congrArg (· ≫ _) ((P.rightHom X).functor.map_id _)).trans (Category.id_comp _)

variable {X Y} {Sh : ActionShape.{w, v, u} k A}

/-- All `1 ⊠ Ψ j`. -/
abbrev oneLeftBox (Ψ : Multi Sh X) : Multi Sh (P.obj (regular k A) X) :=
  (P.boxes (Multi.leafProbe (regular k A)) Ψ).reindex
    (ShapeMap.insertLeft (Sh₀ := ActionShape.leaf (regular k A)) (𝟙_ A))

/-- All `Ψ j ⊠ 1`. -/
abbrev oneRightBox (Ψ : Multi Sh X) : Multi Sh (P.obj X (regular k A)) :=
  (P.boxes Ψ (Multi.leafProbe (regular k A))).reindex
    (ShapeMap.insertRight (Sh₀ := ActionShape.leaf (regular k A)) (𝟙_ A))

/-- The left unitor on a box with the marked factor. -/
def leftBox (Ψ : Multi Sh X) : Multi.pushObj (P.leftHom X) (P.oneLeftBox Ψ) ≅ Ψ :=
  Multi.pushIso _ (Multi.reindexIso _ (P.boxesCongr (Multi.reindexId _).symm
      (Multi.leafReindex Ψ).symm ≪≫ P.boxesReindex _ _ _ _) ≪≫
    Multi.reindexComp _ _ _ ≪≫
    Multi.insertLeftSquare (Sh₀ := ActionShape.leaf (regular k A)) (𝟙_ A) (ShapeMap.ofMulti Ψ) _ ≪≫
    (Multi.reindexComp _ _ _).symm) ≪≫
  Multi.pushReindex _ _ _ ≪≫ Multi.reindexIso _ (P.leftProbeIso X) ≪≫ Multi.leafReindex Ψ

/-- The right unitor on a box with the marked factor. -/
def rightBox (Ψ : Multi Sh X) : Multi.pushObj (P.rightHom X) (P.oneRightBox Ψ) ≅ Ψ :=
  Multi.pushIso _ (Multi.reindexIso _ (P.boxesCongr (Multi.leafReindex Ψ).symm
      (Multi.reindexId _).symm ≪≫ P.boxesReindex _ _ _ _) ≪≫
    Multi.reindexComp _ _ _ ≪≫
    Multi.insertRightSquare (Sh₀ := ActionShape.leaf (regular k A)) (𝟙_ A) (ShapeMap.ofMulti Ψ) _ ≪≫
    (Multi.reindexComp _ _ _).symm) ≪≫
  Multi.pushReindex _ _ _ ≪≫ Multi.reindexIso _ (P.rightProbeIso X) ≪≫ Multi.leafReindex Ψ

theorem leftBox_app (Ψ : Multi Sh X) (j : Sh.I) :
    (P.leftBox Ψ).hom.nat.app j = (P.boxLeftOne (Ψ.functor.obj j)).hom := by
  have h : (P.boxesCongr (Multi.reindexId (Multi.leafProbe (regular k A))).symm
      (Multi.leafReindex Ψ).symm).hom.nat.app ((𝟙_ A), j) = 𝟙 _ := by
    refine (P.boxesCongr_app (Multi.reindexId (Multi.leafProbe (regular k A))).symm
      (Multi.leafReindex Ψ).symm (𝟙_ A) j).trans ?_
    rw [Multi.reindexId_symm_app, Multi.leafReindex_symm_app]
    exact P.pureHom_id _ _
  rw [leftBox]
  simp only [Multi.trans_app, Multi.pushIso_app, Multi.pushReindex_app, Multi.reindexIso_app,
    Multi.reindexComp_app, Multi.reindexComp_symm_app, Multi.insertLeftSquare_app,
    Multi.leafReindex_app, boxesReindex_app, leftProbeIso_app]
  erw [h]
  repeat erw [Category.id_comp]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

theorem rightBox_app (Ψ : Multi Sh X) (j : Sh.I) :
    (P.rightBox Ψ).hom.nat.app j = (P.boxRightOne (Ψ.functor.obj j)).hom := by
  have h : (P.boxesCongr (Multi.leafReindex Ψ).symm
      (Multi.reindexId (Multi.leafProbe (regular k A))).symm).hom.nat.app (j, (𝟙_ A)) = 𝟙 _ := by
    refine (P.boxesCongr_app (Multi.leafReindex Ψ).symm
      (Multi.reindexId (Multi.leafProbe (regular k A))).symm j (𝟙_ A)).trans ?_
    rw [Multi.reindexId_symm_app, Multi.leafReindex_symm_app]
    exact P.pureHom_id _ _
  rw [rightBox]
  simp only [Multi.trans_app, Multi.pushIso_app, Multi.pushReindex_app, Multi.reindexIso_app,
    Multi.reindexComp_app, Multi.reindexComp_symm_app, Multi.insertRightSquare_app,
    Multi.leafReindex_app, boxesReindex_app, rightProbeIso_app]
  erw [h]
  repeat erw [Category.id_comp]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- A box with the marked factor in front is dense when the other factor is. -/
theorem isDense_oneLeftBox {Ψ : Multi Sh X} (h : Ψ.IsDense) : (P.oneLeftBox Ψ).IsDense :=
  Multi.IsDense.of_push (P.isEquivalence_leftHom X) (h.of_iso (P.leftBox Ψ).symm)

/-- A box with the marked factor at the end is dense when the other factor is. -/
theorem isDense_oneRightBox {Ψ : Multi Sh X} (h : Ψ.IsDense) : (P.oneRightBox Ψ).IsDense :=
  Multi.IsDense.of_push (P.isEquivalence_rightHom X) (h.of_iso (P.rightBox Ψ).symm)

end Products

end TensorCat.Suspension

end
