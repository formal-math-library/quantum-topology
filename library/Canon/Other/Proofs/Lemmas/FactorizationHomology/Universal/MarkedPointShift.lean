import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Bridges
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Cocone

/-!
# Actions as shifted cocones

A comparison at a marked interval followed by a functor is an isomorphism of the cocone acted on
with the shifted cocone. Shifting is functorial in the transformations of cocones, which commute
with all operations on families of discs.

## Main definitions

* `Canon.MarkedInterval.JoinCoconeIso.toShiftIso`: a comparison as an isomorphism of cocones.
* `Canon.MarkedInterval.shiftCoconeFunctor`: shifting, on cocones with their transformations.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE vE' uE' uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}

namespace DiscCocone.Transformation

variable {σ σ' : DiscCocone k A E o} (f : σ.Transformation σ') {r : ℕ}

/-- Transformations commute with casts. -/
@[reassoc]
theorem cast_comm {e e' : DiscEmbeddings o r} {X X' : Fin r → A} (he : e = e') (hX : X = X') :
    ((f.app r).app ⟨e⟩).app X ≫ (σ'.value.cast he hX).hom =
      (σ.value.cast he hX).hom ≫ ((f.app r).app ⟨e'⟩).app X' := by
  subst he hX
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Transformations commute with transport. -/
@[reassoc]
theorem transport_comm {e e' : DiscEmbeddings o r} (p : Path e e') (X : Fin r → A) :
    ((f.app r).app ⟨e⟩).app X ≫ (σ'.value.transport p X).hom =
      (σ.value.transport p X).hom ≫ ((f.app r).app ⟨e'⟩).app X :=
  (congr_app ((f.app r).naturality (X := FundamentalGroupoid.mk e) (Y := ⟨e'⟩)
    (Path.Homotopic.Quotient.mk p)) X).symm

/-- Transformations commute with renumbering. -/
@[reassoc]
theorem relabelAt_comm (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) (X : Fin r → A) :
    ((f.app r).app ⟨(DiscConfiguration.relabel τ).precomp e⟩).app (X ∘ τ) ≫
        (DiscValue.relabelAt (σ'.relabel τ) e X).hom =
      (DiscValue.relabelAt (σ.relabel τ) e X).hom ≫ ((f.app r).app ⟨e⟩).app X :=
  (congr_app (congr_app (f.relabel_comm τ) ⟨e⟩) X).symm

/-- Transformations commute with moves. -/
@[reassoc]
theorem move_comm (τ : Equiv.Perm (Fin r)) {e e' : DiscEmbeddings o r} {X X' : Fin r → A}
    (he : e' = (DiscConfiguration.relabel τ).precomp e) (hX : X' = X ∘ τ) :
    ((f.app r).app ⟨e'⟩).app X' ≫ (σ'.move τ he hX).hom =
      (σ.move τ he hX).hom ≫ ((f.app r).app ⟨e⟩).app X := by
  rw [move, move, Iso.trans_hom, Iso.trans_hom, f.cast_comm_assoc, f.relabelAt_comm,
    Category.assoc]

/-- Transformations commute with fusion. -/
@[reassoc]
theorem fuseAt_comm (e : DiscEmbeddings o (r + 1)) (X : Fin (r + 2) → A) :
    ((f.app (r + 2)).app ⟨(DiscConfiguration.pair r).precomp e⟩).app X ≫
        (DiscValue.fuseAt σ'.fuse e X).hom =
      (DiscValue.fuseAt σ.fuse e X).hom ≫
        ((f.app (r + 1)).app ⟨e⟩).app ((DiscTuple.merge A r).obj X) :=
  (congr_app (congr_app (f.fuse_comm r) ⟨e⟩) X).symm

/-- Transformations commute with forgetting. -/
@[reassoc]
theorem unitAt_comm (e : DiscEmbeddings o (r + 1)) (X : Fin r → A) :
    ((f.app r).app ⟨(DiscConfiguration.drop r).precomp e⟩).app X ≫
        (DiscValue.unitAt σ'.unit e X).hom =
      (DiscValue.unitAt σ.unit e X).hom ≫
        ((f.app (r + 1)).app ⟨e⟩).app (Fin.cons (𝟙_ A) X) :=
  (congr_app (congr_app (f.unit_comm r) ⟨e⟩) X).symm

end DiscCocone.Transformation

namespace DiscCocone

variable {E' : Type uE'} [Category.{vE'} E'] [Preadditive E'] [Linear k E'] (Φ : E ⥤ E')
  [Φ.Additive] [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ]

/-- A move after a functor. -/
theorem move_postcomp (σ : DiscCocone k A E o) {r : ℕ} (τ : Equiv.Perm (Fin r))
    {e e' : DiscEmbeddings o r} {X X' : Fin r → A}
    (he : e' = (DiscConfiguration.relabel τ).precomp e) (hX : X' = X ∘ τ) :
    (σ.postcomp Φ).move τ he hX = Φ.mapIso (σ.move τ he hX) :=
  trans_eq_mapIso Φ (postcompValue_cast Φ _ _ _) rfl

end DiscCocone

namespace MarkedInterval

variable (I : MarkedInterval o)

/-- A transformation of cocones beside the marked disc. -/
def shiftTransformation (α : A) {σ σ' : DiscCocone k A E o} (f : σ.Transformation σ') :
    (DiscJoining.shiftCocone I.toJoining σ α).Transformation
        (DiscJoining.shiftCocone I.toJoining σ' α) where
  app r := Functor.whiskerRight (Functor.whiskerLeft (FundamentalGroupoid.map (I.join r))
    (f.app (r + 1))) ((Functor.whiskeringLeft _ _ E).obj ((DiscTuple.prepend A r).obj α))
  relabel_comm τ := by
    ext e X
    exact (f.move_comm (fixFirst τ) _ _).symm
  fuse_comm r := by
    ext e X
    show (_ ≫ _ ≫ _) ≫ _ = _ ≫ _ ≫ _ ≫ _
    refine Eq.symm (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (f.move_comm (rotateThree r) _
      (DiscJoining.cons_split α X))).trans (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) ?_)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (f.fuseAt_comm _ _)).trans
      (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) ?_)
    exact f.move_comm (swapFirst r) rfl (DiscJoining.merge_split α X)
  unit_comm r := by
    ext e X
    show (_ ≫ _ ≫ _) ≫ _ = _ ≫ _ ≫ _ ≫ _
    refine Eq.symm (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (f.cast_comm (I.join_drop e.as)
      rfl)).trans (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) ?_)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (f.unitAt_comm _ _)).trans
      (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) ?_)
    exact f.move_comm (swapFirst r) rfl (DiscJoining.cons_addUnit α X)

/-- Shifting, on cocones with their transformations. -/
def shiftCoconeFunctor (α : A) : DiscCoconeCat k A E o ⥤ DiscCoconeCat k A E o where
  obj σ := ⟨DiscJoining.shiftCocone I.toJoining σ.cocone α⟩
  map f := shiftTransformation I α f
  map_id _ := DiscCocone.Transformation.ext (funext fun _ => by ext; rfl)
  map_comp _ _ := DiscCocone.Transformation.ext (funext fun _ => by ext; rfl)

namespace JoinCoconeIso

variable {σ : DiscCocone k A E o} {act : A ⥤ E ⥤ E} {I}
  {E' : Type uE'} [Category.{vE'} E'] [Preadditive E'] [Linear k E'] (Φ : E ⥤ E') [Φ.Additive]
  [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ]

omit [Φ.Additive] [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ] [Linear k E'] [Preadditive E']
  [Preadditive E] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
private theorem map_hom_eq {X Y : E} {f g : X ≅ Y} (h : f = g) : Φ.map f.hom = Φ.map g.hom := by
  rw [h]

/-- A comparison followed by a functor, as an isomorphism onto the shifted cocone. -/
def toShiftHom (T : JoinCoconeIso I σ act) (α : A) [(act.obj α ⋙ Φ).Additive]
    [(act.obj α ⋙ Φ).Linear k] [PreservesColimitsOfSize.{v, v} (act.obj α ⋙ Φ)] :
    (σ.postcomp (act.obj α ⋙ Φ)).Hom (DiscJoining.shiftCocone I.toJoining (σ.postcomp Φ) α) where
  iso r := Functor.isoWhiskerRight ((T.comparison r).app α)
    ((Functor.whiskeringRight _ _ _).obj Φ)
  relabel_comm {r} τ := by
    ext e X
    show Φ.map ((act.obj α).map (DiscValue.relabelAt (σ.relabel τ) e.as X).hom) ≫
        Φ.map (T.comparisonAt e.as α X).hom =
      Φ.map (T.comparisonAt ((DiscConfiguration.relabel τ).precomp e.as) α (X ∘ τ)).hom ≫
        ((σ.postcomp Φ).move (fixFirst τ) (I.join_relabel τ e.as)
          (DiscTuple.cons_fixFirst A α τ X)).hom
    rw [σ.move_postcomp Φ, Functor.mapIso_hom]
    exact (Φ.map_comp _ _).symm.trans
      ((map_hom_eq Φ (T.comparison_relabel τ e.as α X)).trans (Φ.map_comp _ _))
  fuse_comm r := by
    ext e X
    obtain ⟨b, c, X, rfl⟩ : ∃ b c X', X = Fin.cons b (Fin.cons c X') :=
      ⟨X 0, X 1, fun i => X i.succ.succ,
        funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))⟩
    show Φ.map ((act.obj α).map (DiscValue.fuseAt σ.fuse e.as (Fin.cons b (Fin.cons c X))).hom) ≫
        Φ.map (T.comparisonAt e.as α _).hom =
      Φ.map (T.comparisonAt ((DiscConfiguration.pair r).precomp e.as) α _).hom ≫
        (DiscJoining.shiftFuseAt I.toJoining (σ.postcomp Φ) α e.as _).hom
    rw [show DiscJoining.shiftFuseAt I.toJoining (σ.postcomp Φ) α e.as (Fin.cons b (Fin.cons c X)) =
        Φ.mapIso (DiscJoining.shiftFuseAt I.toJoining σ α e.as (Fin.cons b (Fin.cons c X))) from
      DiscCocone.trans_eq_mapIso Φ (σ.move_postcomp Φ _ _ _)
        (DiscCocone.trans_eq_mapIso Φ rfl (σ.move_postcomp Φ _ _ _)), Functor.mapIso_hom]
    exact (Φ.map_comp _ _).symm.trans ((map_hom_eq Φ ((T.comparison_fuse e.as α b c X).trans
      (congrArg (_ ≪≫ ·) (Iso.trans_assoc _ _ _).symm))).trans (Φ.map_comp _ _))
  unit_comm r := by
    ext e X
    show Φ.map ((act.obj α).map (DiscValue.unitAt σ.unit e.as X).hom) ≫
        Φ.map (T.comparisonAt e.as α _).hom =
      Φ.map (T.comparisonAt ((DiscConfiguration.drop r).precomp e.as) α _).hom ≫
        (DiscJoining.shiftUnitAt I.toJoining (σ.postcomp Φ) α e.as X).hom
    rw [show DiscJoining.shiftUnitAt I.toJoining (σ.postcomp Φ) α e.as X =
        Φ.mapIso (DiscJoining.shiftUnitAt I.toJoining σ α e.as X) from
      DiscCocone.trans_eq_mapIso Φ (DiscCocone.postcompValue_cast Φ _ _ _)
        (DiscCocone.trans_eq_mapIso Φ rfl (σ.move_postcomp Φ _ _ _)), Functor.mapIso_hom]
    exact (Φ.map_comp _ _).symm.trans
      ((map_hom_eq Φ (T.comparison_unit e.as α X)).trans (Φ.map_comp _ _))

/-- A comparison followed by a functor, as an isomorphism of cocones with their
transformations. -/
def toShiftIso (T : JoinCoconeIso I σ act) (α : A) [(act.obj α ⋙ Φ).Additive]
    [(act.obj α ⋙ Φ).Linear k] [PreservesColimitsOfSize.{v, v} (act.obj α ⋙ Φ)] :
    (⟨σ.postcomp (act.obj α ⋙ Φ)⟩ : DiscCoconeCat k A E' o) ≅
      ⟨DiscJoining.shiftCocone I.toJoining (σ.postcomp Φ) α⟩ :=
  (T.toShiftHom Φ α).toIso

end JoinCoconeIso

end MarkedInterval

end Canon

end
