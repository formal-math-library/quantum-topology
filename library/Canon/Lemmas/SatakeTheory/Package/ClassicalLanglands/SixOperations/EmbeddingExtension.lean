import Canon.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Adjunction
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.BimoduleConstants
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddedActions
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TensorPairFunctor

/-!
# The embedding image of an extension from an open

For an open `V` of `Y` with preimage `U` the image `f_*(T ⊗ -)` of the extension from `U` maps to
the extension from `V` of the image, naturally, compatibly with restriction and with a second
action.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.imageExtend`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits SheafOfModules LanglandsStatement
  CochainComplex

universe u

namespace SatakePackage.ClassicalLanglands.CommutingAction

open _root_.ClassicalLanglands

open SatakePackage

/-- The action of a section over a larger open is that of its restriction on the direct image. -/
theorem mapEnd_toGerms {X Y : TopCat.{u}} {f : X ⟶ Y}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {S S' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {N : SheafOfModules.{u} S}
    (a : CommutingAction (inverseImageRing f R.obj) N)
    {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} [Θ.Additive] (hΘ : IsLocalAlong (𝟙 X) Θ)
    {V W : Opens Y} (i : W ≤ V) (p : R.obj.obj (op V))
    (y : (Θ.obj N).val.obj (op ((Opens.map f).obj W))) :
    a.mapEnd hΘ (U := (Opens.map f).obj W) (V := (Opens.map f).obj V)
        ((Opens.map f).map (homOfLE i)).le (toGerms le_rfl p) y =
      (a.map hΘ).act ((Opens.map f).obj W) (toGerms le_rfl (R.obj.map (homOfLE i).op p)) y := by
  refine (a.mapEnd_map hΘ (U := (Opens.map f).obj W) (V := (Opens.map f).obj V)
    ((Opens.map f).map (homOfLE i)).le ((Opens.map f).map (homOfLE i)).le (le_refl _)
    (toGerms le_rfl p) y).symm.trans ?_
  refine congrArg (fun r => a.mapEnd hΘ (U := (Opens.map f).obj W) (V := (Opens.map f).obj W)
    (le_refl _) r y) ?_
  exact Subtype.ext (funext fun z =>
    (TopCat.Presheaf.germ_res_apply R.obj (homOfLE i) (f z.1) z.2 p).symm)

end SatakePackage.ClassicalLanglands.CommutingAction

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands

open SatakePackage

section Sections

variable {X : TopCat.{u}} {A B : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (Θ : SheafOfModules.{u} A ⥤ SheafOfModules.{u} B) {M N N' P : SheafOfModules.{u} A}

/-- A commutative triangle on the sections of the images. -/
private theorem map_app_map_app {a : M ⟶ N} {b : N ⟶ P} {c : M ⟶ P} (h : a ≫ b = c)
    (U : (Opens X)ᵒᵖ) (z : (Θ.obj M).val.obj U) :
    (Θ.map b).val.app U ((Θ.map a).val.app U z) = (Θ.map c).val.app U z := by
  subst h
  rw [Functor.map_comp]
  rfl

/-- A commutative square on the sections of the images. -/
private theorem map_app_map_app_eq {a : M ⟶ N} {b : N ⟶ P} {c : M ⟶ N'} {d : N' ⟶ P}
    (h : a ≫ b = c ≫ d) (U : (Opens X)ᵒᵖ) (z : (Θ.obj M).val.obj U) :
    (Θ.map b).val.app U ((Θ.map a).val.app U z) = (Θ.map d).val.app U ((Θ.map c).val.app U z) :=
  (map_app_map_app Θ h U z).trans (map_app_map_app Θ rfl U z).symm

end Sections

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj)

instance : T.embeddingImage.Additive :=
  inferInstanceAs (Functor.Additive (_ ⋙ _))

/-- Sections of `T ⊗ N` inside the preimage are those of `T` tensor its extension. -/
def imageExtendEquiv (V W : Opens Y) (N : SheafOfModules.{u} A) :=
  T.isLocalAlong_sheafTensorOnSheaves.unitEquiv (U := (Opens.map f).obj (V ⊓ W))
    (V := (Opens.map f).obj V) ((Opens.map f).map (homOfLE inf_le_left)).le N

/-- The image of an extension maps to the extension of the image. -/
def imageExtend (V : Opens Y) (N : SheafOfModules.{u} A) :
    T.embeddingImage.obj ((openDirectImage ((Opens.map f).obj V)).obj N) ⟶
      (openDirectImage V).obj (T.embeddingImage.obj N) :=
  homOfApp
    (M := T.embeddingImage.obj ((openDirectImage ((Opens.map f).obj V)).obj N))
    (N := (openDirectImage V).obj (T.embeddingImage.obj N))
    (fun W => (T.imageExtendEquiv V W N).symm.toAddEquiv.toAddMonoidHom.comp
      (resHom (T.sheafTensorOnSheaves.obj ((extendFromOpen ((Opens.map f).obj V) A).obj N))
        ((Opens.map f).map (homOfLE (inf_le_right : V ⊓ W ≤ W))).le))
    (fun {W W'} i x => (T.imageExtendEquiv V W' N).injective <| by
      refine ((T.imageExtendEquiv V W' N).apply_symm_apply _).trans ?_
      refine (resHom_resHom _ _ ((Opens.map f).map (homOfLE i)).le _).trans ?_
      refine Eq.trans ?_ (PresheafOfModules.naturality_apply
        (T.sheafTensorOnSheaves.map ((extendFromOpenUnit ((Opens.map f).obj V) A).app N)).val
        ((Opens.map f).map (homOfLE (inf_le_inf_left V i))).op _).symm
      refine Eq.trans ?_ (congrArg (resHom
        (T.sheafTensorOnSheaves.obj ((extendFromOpen ((Opens.map f).obj V) A).obj N))
        ((Opens.map f).map (homOfLE (inf_le_inf_left V i))).le)
          ((T.imageExtendEquiv V W N).apply_symm_apply _)).symm
      exact (resHom_resHom _ _ _ _).symm)
    fun W r x => (T.imageExtendEquiv V W N).injective <| by
      refine ((T.imageExtendEquiv V W N).apply_symm_apply _).trans ?_
      refine (resHom_smul (T.sheafTensorOnSheaves.obj _)
        ((Opens.map f).map (homOfLE (inf_le_right : V ⊓ W ≤ W))).le
        (toGerms le_rfl r) x).trans ?_
      refine Eq.trans ?_ ((T.imageExtendEquiv V W N).map_smul
        (toGerms le_rfl (R.obj.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op r)) _).symm
      refine congrArg₂ (· • ·) ?_ ((T.imageExtendEquiv V W N).apply_symm_apply _).symm
      exact Subtype.ext (funext fun y =>
        (TopCat.Presheaf.germ_res_apply R.obj (homOfLE inf_le_right) (f y.1) y.2 r).symm)

variable {T}

theorem imageExtendEquiv_app {V : Opens Y} (N : SheafOfModules.{u} A) (W : Opens Y)
    (x : (T.embeddingImage.obj ((openDirectImage ((Opens.map f).obj V)).obj N)).val.obj (op W)) :
    T.imageExtendEquiv V W N ((T.imageExtend V N).val.app (op W) x) =
      resHom (T.sheafTensorOnSheaves.obj ((extendFromOpen ((Opens.map f).obj V) A).obj N))
        ((Opens.map f).map (homOfLE (inf_le_right : V ⊓ W ≤ W))).le x :=
  (T.imageExtendEquiv V W N).apply_symm_apply _

/-- It is natural. -/
theorem imageExtend_natural (V : Opens Y) {N N' : SheafOfModules.{u} A} (g : N ⟶ N') :
    T.embeddingImage.map ((openDirectImage ((Opens.map f).obj V)).map g) ≫ T.imageExtend V N' =
      T.imageExtend V N ≫ (openDirectImage V).map (T.embeddingImage.map g) :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun ⟨W⟩ => ModuleCat.hom_ext <|
    LinearMap.ext fun x => (T.imageExtendEquiv V W N').injective <| by
      refine (imageExtendEquiv_app N' W _).trans ?_
      have hsq : ∀ z, T.imageExtendEquiv V W N'
          ((T.sheafTensorOnSheaves.map g).val.app (op ((Opens.map f).obj (V ⊓ W))) z) =
          (T.sheafTensorOnSheaves.map ((extendFromOpen ((Opens.map f).obj V) A).map g)).val.app
            (op ((Opens.map f).obj (V ⊓ W))) (T.imageExtendEquiv V W N z) := fun z =>
        map_app_map_app_eq T.sheafTensorOnSheaves (a := g)
          (b := (extendFromOpenUnit ((Opens.map f).obj V) A).app N')
          ((extendFromOpenUnit ((Opens.map f).obj V) A).naturality g) _ z
      refine Eq.trans ?_ (hsq _).symm
      refine Eq.trans ?_ (congrArg _ (imageExtendEquiv_app N W x).symm)
      exact (PresheafOfModules.naturality_apply
        (T.sheafTensorOnSheaves.map ((openDirectImage ((Opens.map f).obj V)).map g)).val
        ((Opens.map f).map (homOfLE (inf_le_right : V ⊓ W ≤ W))).op x).symm

/-- It commutes with restriction. -/
theorem imageExtend_restrict {V V' : Opens Y} (i : V' ≤ V) (N : SheafOfModules.{u} A) :
    T.embeddingImage.map ((SheafHomComplex.directImageRestrict
        (((Opens.map f).map (homOfLE i)).le : (Opens.map f).obj V' ≤ (Opens.map f).obj V)).app N) ≫
          T.imageExtend V' N =
      T.imageExtend V N ≫
        (SheafHomComplex.directImageRestrict i).app (T.embeddingImage.obj N) :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun ⟨W⟩ => ModuleCat.hom_ext <|
    LinearMap.ext fun x => (T.imageExtendEquiv V' W N).injective <| by
      refine (imageExtendEquiv_app N W _).trans ?_
      refine (PresheafOfModules.naturality_apply
        (T.sheafTensorOnSheaves.map ((extendFromOpenMap A
          ((Opens.map f).map (homOfLE i)).le).app N)).val
        ((Opens.map f).map (homOfLE (inf_le_right : V' ⊓ W ≤ W))).op x).symm.trans ?_
      let j : (Opens.map f).obj (V' ⊓ W) ≤ (Opens.map f).obj (V ⊓ W) :=
        ((Opens.map f).map (homOfLE (inf_le_inf_right W i))).le
      let y := (T.imageExtend V N).val.app (op W) x
      have hy : resHom (T.sheafTensorOnSheaves.obj ((extendFromOpen ((Opens.map f).obj V) A).obj N))
          ((Opens.map f).map (homOfLE (inf_le_right : V' ⊓ W ≤ W))).le x =
          (T.sheafTensorOnSheaves.map ((extendFromOpenUnit ((Opens.map f).obj V) A).app N)).val.app
            (op ((Opens.map f).obj (V' ⊓ W))) (resHom (T.sheafTensorOnSheaves.obj N) j y) := by
        refine Eq.trans ?_ (PresheafOfModules.naturality_apply
          (T.sheafTensorOnSheaves.map ((extendFromOpenUnit ((Opens.map f).obj V) A).app N)).val
          (homOfLE j).op y).symm
        refine Eq.trans ?_ (congrArg (resHom
          (T.sheafTensorOnSheaves.obj ((extendFromOpen ((Opens.map f).obj V) A).obj N)) j)
          (imageExtendEquiv_app N W x).symm)
        exact (resHom_resHom _ _ _ _).symm
      refine (congrArg _ hy).trans ?_
      exact map_app_map_app T.sheafTensorOnSheaves
        (extendFromOpenUnit_comp_map ((Opens.map f).obj V) ((Opens.map f).obj V')
          ((Opens.map f).map (homOfLE i)).le N) _ (resHom (T.sheafTensorOnSheaves.obj N) j y)

/-- It carries the endomorphism of a section over `f⁻¹V` to that on the sections inside. -/
theorem imageExtend_extendEnd {N : SheafOfModules.{u} A}
    (a : CommutingAction (inverseImageRing f R.obj) N) (V W : Opens Y)
    (q : (inverseImageRing f R.obj).obj.obj (op ((Opens.map f).obj V)))
    (x : (T.embeddingImage.obj ((openDirectImage ((Opens.map f).obj V)).obj N)).val.obj (op W)) :
    (T.imageExtend V N).val.app (op W) ((T.embeddingImage.map (a.extendEnd q)).val.app (op W) x) =
      a.mapEnd T.isLocalAlong_sheafTensorOnSheaves (U := (Opens.map f).obj (V ⊓ W))
        ((Opens.map f).map (homOfLE inf_le_left)).le q ((T.imageExtend V N).val.app (op W) x) := by
  refine (T.imageExtendEquiv V W N).injective ?_
  refine Eq.trans ?_ (a.unitEquiv_mapEnd T.isLocalAlong_sheafTensorOnSheaves
    (U := (Opens.map f).obj (V ⊓ W)) (V := (Opens.map f).obj V)
    ((Opens.map f).map (homOfLE inf_le_left)).le _ _).symm
  refine (imageExtendEquiv_app N W _).trans ?_
  refine Eq.trans ?_ (congrArg _ (imageExtendEquiv_app N W x).symm)
  exact (PresheafOfModules.naturality_apply
          (T.sheafTensorOnSheaves.map (a.extendEnd q)).val
          ((Opens.map f).map (homOfLE (inf_le_right : V ⊓ W ≤ W))).op x).symm

variable {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}

/-- The second action of a module over `A ⊗ f⁻¹R`. -/
abbrev pairAction (N : SheafOfModules.{u} (pairSheaf γ (α.pullback f))) :=
  (isTensorPair_pairPresheaf γ (α.pullback f)).moduleAction (φ := (pairFirst γ (α.pullback f)))
      (π := (pairSecond γ (α.pullback f))) rfl rfl N

variable {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

include h hφ hπ in
/-- The image of an extension followed by a map commuting with two actions commutes with the
endomorphisms of a section. -/
theorem imageExtend_action {N : SheafOfModules.{u} A}
    (a : CommutingAction (inverseImageRing f R.obj) N) {M : SheafOfModules.{u} E}
    (g : T.embeddingImage.obj N ⟶ (SheafOfModules.restrictScalars φ).obj M)
    (hg : (a.map T.isLocalAlong_sheafTensorOnSheaves).pushforward.IsHom (h.moduleAction hφ hπ M) g)
    (V : Opens Y) (p : R.obj.obj (op V)) :
    T.embeddingImage.map (a.extendEnd (V := (Opens.map f).obj V) (toGerms le_rfl p)) ≫
        T.imageExtend V N ≫ (openDirectImage V).map g =
      (T.imageExtend V N ≫ (openDirectImage V).map g) ≫
        SheafHomComplex.actionHom (fun U => h.map_mul_comm hφ hπ U.unop) M V p :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun ⟨W⟩ => ModuleCat.hom_ext <|
    LinearMap.ext fun x =>
      (congrArg (g.val.app (op (V ⊓ W))) ((imageExtend_extendEnd a V W (toGerms le_rfl p) x).trans
        (a.mapEnd_toGerms T.isLocalAlong_sheafTensorOnSheaves (inf_le_left : V ⊓ W ≤ V) p _))).trans
          (hg (V ⊓ W) (R.obj.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op p) _)

end SatakePackage.ClassicalLanglands.RelativeBimodule

end
