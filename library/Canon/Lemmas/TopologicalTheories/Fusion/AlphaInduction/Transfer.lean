/-
Module structures carried along pseudonatural equivalences.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.ActionFaces
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cells

/-!
# Module structures along pseudonatural equivalences

A pseudonatural equivalence `θ` from the pseudofunctor of a module 2-functor `F` to a
pseudofunctor `G`, with equivalences `χ` and naturality cells of `G` that lie over those of `F`,
makes `G` a module 2-functor: precomposition with components of `θ` is fully faithful, so every
cell and every equation of `F` descends.

## Main definitions

* `FarTopology.Fusion.EquivalenceTransfer`: the data.
* `FarTopology.Fusion.EquivalenceTransfer.module`: the module 2-functor on `G`.
* `FarTopology.Fusion.EquivalenceTransfer.transformation`: `θ` as a module transformation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

/-- The square of a transformation at a 1-morphism, read from the components. -/
abbrev transSq {F G : M ⥤ᵖ N} (θ : F ⟶ G) {m m' : M} (x : m ⟶ m') :
    θ.app m ≫ G.map x ≅ F.map x ≫ θ.app m' :=
  (θ.naturality x).symm

/-- A pseudonatural equivalence out of a module 2-functor `F` with candidate comparisons on its
target whose naturality cells lie over those of `F`. -/
structure EquivalenceTransfer (F : ModuleTwoFunctor A B) (G : M ⥤ᵖ N) where
  /-- The transformation. -/
  trans : F.toPseudofunctor ⟶ G
  isEquivalence_app (m : M) : Bicategory.IsEquivalence (trans.app m)
  /-- The comparisons of the target. -/
  χApp (c : C) (m : M) : B.actObj c (G.obj m) ⟶ G.obj (A.actObj c m)
  isEquivalence_χApp (c : C) (m : M) : Bicategory.IsEquivalence (χApp c m)
  /-- The comparisons lie over those of `F`. -/
  χSq (c : C) (m : M) :
    B.actHom (𝟙 c) (trans.app m) ≫ χApp c m ≅ F.χApp c m ≫ trans.app (A.actObj c m)
  /-- The naturality cells of the comparisons. -/
  χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    B.actHom f (G.map x) ≫ χApp c' m' ≅ χApp c m ≫ G.map (A.actHom f x)
  squareComm_χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    SquareComm (pasteNat (B.actNat (idNat f).symm (transSq trans x)) (χSq c' m'))
      (pasteNat (χSq c m) (transSq trans (A.actHom f x))) (F.χNat f x).hom (χNat f x).hom

namespace EquivalenceTransfer

variable {F : ModuleTwoFunctor A B} {G : M ⥤ᵖ N} (S : EquivalenceTransfer F G)

/-- A component of the transformation acted on by an object is an equivalence. -/
theorem isEquivalence_act (c : C) (m : M) :
    Bicategory.IsEquivalence (B.actHom (𝟙 c) (S.trans.app m)) :=
  SymBicatGeneral.isEquivalence_pseudofunctor_map (B.actBy c) (S.isEquivalence_app m)

/-- 2-morphisms over the same one along a component acted on by an object are equal. -/
theorem eq_of_actSquareComm {c : C} {m : M} {d a' : N} {l' : a' ⟶ d}
    {u u₂ : B.actObj c (F.obj m) ⟶ a'} {v v₂ : B.actObj c (G.obj m) ⟶ d}
    {σ : B.actHom (𝟙 c) (S.trans.app m) ≫ v ≅ u ≫ l'}
    {σ₂ : B.actHom (𝟙 c) (S.trans.app m) ≫ v₂ ≅ u₂ ≫ l'}
    {s s' : u ⟶ u₂} {t t' : v ⟶ v₂} (h : SquareComm σ σ₂ s t) (h' : SquareComm σ σ₂ s' t')
    (hs : s = s') : t = t' :=
  (S.isEquivalence_act c m).whiskerLeft_injective ((cancel_mono σ₂.hom).1 (h.trans (hs ▸ h').symm))

/-- An invertible 2-morphism descends along a component acted on by an object. -/
theorem exists_iso {c : C} {m : M} {d a' : N} {l' : a' ⟶ d}
    {u u₂ : B.actObj c (F.obj m) ⟶ a'} {v v₂ : B.actObj c (G.obj m) ⟶ d}
    (σ : B.actHom (𝟙 c) (S.trans.app m) ≫ v ≅ u ≫ l')
    (σ₂ : B.actHom (𝟙 c) (S.trans.app m) ≫ v₂ ≅ u₂ ≫ l') (e : u ≅ u₂) :
    ∃ f : v ≅ v₂, SquareComm σ σ₂ e.hom f.hom := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := S.isEquivalence_act c m
  let P := (Bicategory.Equivalence.mkOfAdjointifyCounit i j).precompEquivalence d
  let T := σ ≪≫ whiskerRightIso e l' ≪≫ σ₂.symm
  refine ⟨P.fullyFaithfulFunctor.preimageIso T, ?_⟩
  have h : B.actHom (𝟙 c) (S.trans.app m) ◁ (P.fullyFaithfulFunctor.preimageIso T).hom = T.hom :=
    P.fullyFaithfulFunctor.map_preimage T.hom
  simp [SquareComm, h, T]

/-- The transformation commutes with the images of 2-morphisms. -/
theorem squareComm_map₂ {m m' : M} {x y : m ⟶ m'} (φ : x ⟶ y) :
    SquareComm (transSq S.trans x) (transSq S.trans y) (F.map₂ φ) (G.map₂ φ) :=
  SquareComm.of_legsComm (S.trans.naturality_naturality φ)

/-- The transformation commutes with the unit constraints. -/
theorem squareComm_mapId (m : M) :
    SquareComm (transSq S.trans (𝟙 m)) (idNat (S.trans.app m)) (F.mapId m).hom (G.mapId m).hom := by
  have h₀ : LegsComm (S.trans.naturality (𝟙 m)) (idNat (S.trans.app m)).symm
      (F.mapId m).hom (G.mapId m).hom := by
    simp [LegsComm, idNat, S.trans.naturality_id m]
  exact SquareComm.of_legsComm h₀

/-- The transformation commutes with the composition constraints. -/
theorem squareComm_mapComp {m m' m'' : M} (x : m ⟶ m') (y : m' ⟶ m'') :
    SquareComm (transSq S.trans (x ≫ y)) (pasteNat (transSq S.trans x) (transSq S.trans y))
      (F.mapComp x y).hom (G.mapComp x y).hom := by
  have h := SquareComm.of_legsComm
    (LegsComm.inv (F.mapComp x y).symm (G.mapComp x y).symm (S.trans.naturality_sqVPaste x y))
  rw [sqVPaste_symm] at h
  exact h

/-- The comparisons of the target as a transformation. -/
def χ : ((Pseudofunctor.id C).prod G).comp B.act ⟶ A.act.comp G where
  app p := S.χApp p.1 p.2
  naturality f := S.χNat f.1 f.2
  naturality_naturality {p q f g} ζ :=
    S.eq_of_actSquareComm
      (((B.face_map₂ ζ.1 (S.squareComm_map₂ ζ.2)).whiskerRight (S.χSq q.1 q.2)).comp
        (S.squareComm_χNat g.1 g.2))
      ((S.squareComm_χNat f.1 f.2).comp
        ((S.squareComm_map₂ (A.act.map₂ ζ)).whiskerLeft (S.χSq p.1 p.2)))
      (F.χ.naturality_naturality ζ)
  naturality_id p :=
    S.eq_of_actSquareComm
      ((S.squareComm_χNat (𝟙 p.1) (𝟙 p.2)).comp
        (((S.squareComm_map₂ (A.act.mapId p).hom).comp
          (S.squareComm_mapId (A.actObj p.1 p.2))).whiskerLeft (S.χSq p.1 p.2)))
      ((((B.face_map₂ (𝟙 (𝟙 p.1)) (S.squareComm_mapId p.2)).comp
        (B.face_mapId p.1 (S.trans.app p.2))).whiskerRight (S.χSq p.1 p.2)).comp
          ((SquareComm.leftUnitor_hom _).comp
            (SquareComm.inv (ρ_ _) (ρ_ _) (SquareComm.rightUnitor_hom _))))
      (F.χ.naturality_id p)
  naturality_comp {p _ r} f g :=
    S.eq_of_actSquareComm
      ((S.squareComm_χNat (f.1 ≫ g.1) (f.2 ≫ g.2)).comp
        (((S.squareComm_map₂ (A.act.mapComp f g).hom).comp
          (S.squareComm_mapComp _ _)).whiskerLeft (S.χSq p.1 p.2)))
      ((((B.face_map₂ (𝟙 (f.1 ≫ g.1)) (S.squareComm_mapComp f.2 g.2)).comp
        (B.face_mapComp f.1 g.1 _ _)).whiskerRight (S.χSq r.1 r.2)).comp <|
        (SquareComm.associator_hom _ _ _).comp <|
        ((S.squareComm_χNat g.1 g.2).whiskerLeft _).comp <|
        (SquareComm.associator_inv _ _ _).comp <|
        ((S.squareComm_χNat f.1 f.2).whiskerRight _).comp (SquareComm.associator_hom _ _ _))
      (F.χ.naturality_comp f g)

/-- The target with its comparisons. -/
def data : ModuleTwoFunctorData A B where
  toPseudofunctor := G
  χ := S.χ
  χ_isEquivalence p := by
    obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := S.isEquivalence_χApp p.1 p.2
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit i j, rfl⟩

/-- The square along which the associativity cells descend. -/
abbrev ωSource (a b : C) (m : M) :
    B.actHom (𝟙 (MC.tensorObj a b)) (S.trans.app m) ≫
        (S.χApp (MC.tensorObj a b) m ≫ G.map (A.assocApp a b m)) ≅
      (F.χApp (MC.tensorObj a b) m ≫ F.map (A.assocApp a b m)) ≫
        S.trans.app (A.actObj a (A.actObj b m)) :=
  pasteNat (S.χSq (MC.tensorObj a b) m) (transSq S.trans (A.assocApp a b m))

/-- The square to which the associativity cells descend. -/
abbrev ωTarget (a b : C) (m : M) :
    B.actHom (𝟙 (MC.tensorObj a b)) (S.trans.app m) ≫ (B.assocApp a b (G.obj m) ≫
        B.actHom (𝟙 a) (S.χApp b m) ≫ S.χApp a (A.actObj b m)) ≅
      (B.assocApp a b (F.obj m) ≫ B.actHom (𝟙 a) (F.χApp b m) ≫ F.χApp a (A.actObj b m)) ≫
        S.trans.app (A.actObj a (A.actObj b m)) :=
  pasteNat (B.assocIdNat a b (S.trans.app m))
    (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b m)) (S.χSq a (A.actObj b m)))

/-- The descended associativity cell. -/
def ω (a b : C) (m : M) : S.data.AssocCell a b m :=
  (S.exists_iso (S.ωSource a b m) (S.ωTarget a b m) (F.ω a b m)).choose

/-- The associativity cells lie over those of `F`. -/
theorem squareComm_ω (a b : C) (m : M) :
    SquareComm (S.ωSource a b m) (S.ωTarget a b m) (F.ω a b m).hom (S.ω a b m).hom :=
  (S.exists_iso (S.ωSource a b m) (S.ωTarget a b m) (F.ω a b m)).choose_spec

/-- The square to which the unit cells descend. -/
abbrev γTarget (m : M) :=
  pasteNat (S.χSq MC.tensorUnit.unit m) (transSq S.trans (A.unitApp m))

/-- The descended unit cell. -/
def γ (m : M) : S.data.UnitCell m :=
  (S.exists_iso (B.unitNat (S.trans.app m)) (S.γTarget m) (F.γ m)).choose

/-- The unit cells lie over those of `F`. -/
theorem squareComm_γ (m : M) :
    SquareComm (B.unitNat (S.trans.app m)) (S.γTarget m) (F.γ m).hom (S.γ m).hom :=
  (S.exists_iso (B.unitNat (S.trans.app m)) (S.γTarget m) (F.γ m)).choose_spec

/-- The naturality cells of the comparisons of the data. -/
theorem data_χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    S.data.χNat f x = S.χNat f x := rfl

/-- The descended associativity cells form a modification. -/
theorem ω_naturality {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :
    B.actHom (MC.tensorHom f g) (G.map x) ◁ (S.ω a' b' m').hom ≫
        (pasteNat (B.assocNat f g (G.map x))
          (pasteNat (B.actNat (idNat f) (S.data.χNat g x))
            (S.data.χNat f (A.actHom g x)))).hom =
      (pasteNat (S.data.χNat (MC.tensorHom f g) x)
          (G.mapSquare (A.assocNat f g x))).hom ≫
        (S.ω a b m).hom ▷ G.map (A.actHom f (A.actHom g x)) := by
  have h := F.ω_naturality f g x
  simp only [Pseudofunctor.mapSquare, pasteNat, idNat, ActionData.actNat, ActionData.actComp,
    ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    data_χNat] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := pasteNat (B.actNat (idNat (MC.tensorHom f g)).symm (transSq S.trans x))
      (S.ωSource a' b' m'))
    (σ₂ := pasteNat (S.ωTarget a b m) (transSq S.trans (A.actHom f (A.actHom g x))))
    ?_ ?_ h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact S.squareComm_χNat _ _
    | exact S.squareComm_ω _ _ _
    | exact S.squareComm_map₂ _
    | exact S.squareComm_mapComp _ _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _)
    | exact ActionData.face_mapComp B.toActionData _ _ _ _
    | exact SquareComm.inv _ _ (ActionData.face_mapComp B.toActionData _ _ _ _)
    | exact ActionData.face_assocNat B.toActionData _ _ _
    | apply ActionData.face_map₂ B.toActionData

/-- The descended unit cells form a modification. -/
theorem γ_naturality {m m' : M} (x : m ⟶ m') :
    B.actHom (𝟙 MC.tensorUnit.unit) (G.map x) ◁ (S.γ m').hom ≫
        (pasteNat (S.data.χNat (𝟙 MC.tensorUnit.unit) x)
          (G.mapSquare (A.unitNat x))).hom =
      (B.unitNat (G.map x)).hom ≫ (S.γ m).hom ▷ G.map x := by
  have h := F.γ_naturality x
  simp only [Pseudofunctor.mapSquare, pasteNat, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, data_χNat] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := pasteNat (B.actNat (idNat (𝟙 MC.tensorUnit.unit)).symm (transSq S.trans x))
      (B.unitNat (S.trans.app m')))
    (σ₂ := pasteNat (S.γTarget m) (transSq S.trans x))
    ?_ ?_ h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact S.squareComm_χNat _ _
    | exact S.squareComm_γ _
    | exact S.squareComm_map₂ _
    | exact S.squareComm_mapComp _ _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _)
    | exact ActionData.face_unitNat B.toActionData _

-- The axiom is a composite of some forty cells, each descended in turn.
set_option maxHeartbeats 1600000 in
/-- The descended cells satisfy the equation at `(a, b, c, m)`. -/
theorem assoc_axiom : S.data.AssocAxiom S.ω := by
  intro a b c m
  have h := F.assoc_axiom a b c m
  simp only [ModuleTwoFunctorData.assocSource, ModuleTwoFunctorData.assocTarget,
    Pseudofunctor.mapComp₃, bicategoricalComp, BicategoricalCoherence.iso,
    ActionData.actComp, ActionData.actHomIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := pasteNat (S.χSq (MC.tensorObj (MC.tensorObj a b) c) m)
      (pasteNat (transSq S.trans (A.actHom (MC.assocApp a b c) (𝟙 m)))
        (pasteNat (transSq S.trans (A.assocApp a (MC.tensorObj b c) m))
          (transSq S.trans (A.actHom (𝟙 a) (A.assocApp b c m))))))
    (σ₂ := pasteNat (B.assocIdNat (MC.tensorObj a b) c (S.trans.app m))
      (pasteNat (B.assocIdNat a b (B.actHom (𝟙 c) (S.trans.app m)))
        (pasteNat (B.actNat (idNat (𝟙 a)).symm (B.actNat (idNat (𝟙 b)).symm (S.χSq c m)))
          (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b (A.actObj c m)))
            (S.χSq a (A.actObj b (A.actObj c m)))))))
    ?_ ?_ h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.refl _
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_χNat _ _)
    | exact S.squareComm_ω _ _ _
    | exact S.squareComm_map₂ _
    | exact S.squareComm_mapId _
    | exact S.squareComm_mapComp _ _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _)
    | exact ActionData.face_mapComp B.toActionData _ _ _ _
    | exact SquareComm.inv _ _ (ActionData.face_mapComp B.toActionData _ _ _ _)
    | exact ActionData.face_assocNat B.toActionData _ _ _
    | exact B.face_pentagonator _ _ _ _
    | apply ActionData.face_map₂ B.toActionData

/-- The descended cells satisfy the equation at `(a, I, m)`. -/
theorem unit_axiom : S.data.UnitAxiom S.ω S.γ := by
  intro a m
  have h := F.unit_axiom a m
  simp only [bicategoricalComp, BicategoricalCoherence.iso,
    ActionData.actComp, ActionData.actHomIso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
  refine S.eq_of_actSquareComm
    (σ := pasteNat (S.ωSource a MC.tensorUnit.unit m)
      (transSq S.trans (A.actHom (𝟙 a) (A.unitApp m))))
    (σ₂ := pasteNat (B.actNat (idNat (MC.tensorUnit.rApp a)).symm (idNat (S.trans.app m)))
      (S.χSq a m))
    ?_ ?_ h
  all_goals repeat' first
    | apply SquareComm.comp
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight
    | exact SquareComm.refl _
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_χNat _ _)
    | exact S.squareComm_ω _ _ _
    | exact SquareComm.inv _ _ (S.squareComm_γ _)
    | exact S.squareComm_map₂ _
    | exact S.squareComm_mapId _
    | exact SquareComm.inv _ _ (S.squareComm_mapComp _ _)
    | exact SquareComm.inv _ _ (ActionData.face_mapComp B.toActionData _ _ _ _)
    | exact SquareComm.inv _ _ (B.face_mu _ _)
    | apply ActionData.face_map₂ B.toActionData

/-- **The module 2-functor on the target.** -/
def module : ModuleTwoFunctor A B where
  toModuleTwoFunctorData := S.data
  ω := S.ω
  ω_naturality := S.ω_naturality
  γ := S.γ
  γ_naturality := S.γ_naturality
  assoc_axiom := S.assoc_axiom
  unit_axiom := S.unit_axiom

/-- **The transformation is one of module 2-functors.** -/
def transformation : F ⟶ S.module where
  trans := S.trans
  comparison c m := (S.χSq c m).symm
  comparison_naturality f x := by
    refine (core_cube_iff _ _ _ _ _ _).2 ?_
    have h := S.squareComm_χNat f x
    rw [← show (B.actNat (idNat f) (S.trans.naturality x)).symm =
      B.actNat (idNat f).symm (transSq S.trans x) from B.actNat_symm _ _] at h
    exact h
  assoc_axiom a b m := by
    refine (core_assocPrism_iff _ _ _ _ _
      (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (S.χSq b m).symm)
      (B.assocIdNat a b (S.trans.app m))).2 ?_
    have h := S.squareComm_ω a b m
    rw [ωTarget, idNat_id_eq_refl,
      ← show (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (S.χSq b m).symm).symm =
        B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)).symm (S.χSq b m) from B.actNat_symm _ _] at h
    exact h
  unit_axiom m := (core_unitPrism_iff _ _ _ _ _).2 (S.squareComm_γ m)

end EquivalenceTransfer

end FarTopology.Fusion
