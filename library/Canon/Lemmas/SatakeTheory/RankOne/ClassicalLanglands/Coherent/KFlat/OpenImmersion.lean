import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Cech.AffinePushforward
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.DerivedAdjunctionModel

/-!
# Direct images of K-flat complexes along flat affine morphisms

The direct image of a K-flat complex of quasi-coherent sheaves along a flat affine morphism, for
instance the inclusion of an affine open of a separated scheme, is K-flat, so inverse and direct
image form an adjunction of categories of K-flat complexes. Both preserve quasi-isomorphisms, the
counit is invertible for an open immersion, and they commute with every change of base.

## Main definitions and results

* `Scheme.kFlatPushforward`, `Scheme.kFlatPullbackPushforwardAdjunction`;
* `Scheme.isIso_kFlatPullbackPushforwardAdjunction_counit`;
* `Scheme.kFlatQuasiIso_map_kFlatPullback`, `Scheme.kFlatQuasiIso_map_kFlatPushforward`;
* `Scheme.kFlatBaseChangeIso`: base change;
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

/-- A square of additive functors that commutes on the terms of some complexes commutes on these
complexes. -/
def mapComplexSquareIso {A B A' B' : Type*} [Category* A] [Category* B] [Category* A']
    [Category* B'] [Preadditive A] [Preadditive B] [Preadditive A'] [Preadditive B'] {F : A ⥤ B}
    {G : B ⥤ B'} {G' : A ⥤ A'} {F' : A' ⥤ B'} [F.Additive] [G.Additive] [G'.Additive] [F'.Additive]
    {p : ObjectProperty (CochainComplex A ℤ)} {q : ObjectProperty (CochainComplex B ℤ)}
    {p' : ObjectProperty (CochainComplex A' ℤ)} {q' : ObjectProperty (CochainComplex B' ℤ)}
    (hF : ∀ K : p.FullSubcategory, q ((F.mapHomologicalComplex (.up ℤ)).obj K.obj))
    (hG : ∀ K : q.FullSubcategory, q' ((G.mapHomologicalComplex (.up ℤ)).obj K.obj))
    (hG' : ∀ K : p.FullSubcategory, p' ((G'.mapHomologicalComplex (.up ℤ)).obj K.obj))
    (hF' : ∀ K : p'.FullSubcategory, q' ((F'.mapHomologicalComplex (.up ℤ)).obj K.obj))
    (b : F ⋙ G ⟶ G' ⋙ F') (hb : ∀ K : p.FullSubcategory, ∀ n, IsIso (b.app (K.obj.X n))) :
    q.lift (p.ι ⋙ F.mapHomologicalComplex (.up ℤ)) hF ⋙
        q'.lift (q.ι ⋙ G.mapHomologicalComplex (.up ℤ)) hG ≅
      p'.lift (p.ι ⋙ G'.mapHomologicalComplex (.up ℤ)) hG' ⋙
        q'.lift (p'.ι ⋙ F'.mapHomologicalComplex (.up ℤ)) hF' :=
  NatIso.ofComponents (fun K ↦ q'.isoMk (HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ haveI := hb K n; asIso (b.app (K.obj.X n))) fun _ _ _ ↦ (b.naturality _).symm))
    fun φ ↦ InducedCategory.hom_ext
      (HomologicalComplex.hom_ext _ _ fun n ↦ b.naturality (φ.hom.f n))

variable {X U : Scheme.{u}} (f : U ⟶ X)

/-- Sections of a direct image over an open, as sections over its preimage with restricted
scalars. -/
def pushforwardSectionsEquiv (V : X.Opens) (M : U.Modules) :
    Γ((pushforward f).obj M, V) ≃ₗ[Γ(X, V)]
      (ModuleCat.restrictScalars (f.app V).hom).obj
        (((toPresheafOfModules U).obj M).obj (op (f ⁻¹ᵁ V))) where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The complex of sections of a direct image over an open. -/
def sectionsComplexPushforwardIso (V : X.Opens) (K : CochainComplex U.Modules ℤ) :
    sectionsComplex (((pushforward f).mapHomologicalComplex _).obj K) V ≅
      CochainComplex.restrict (f.app V).hom (sectionsComplex K (f ⁻¹ᵁ V)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (pushforwardSectionsEquiv f V (K.X n)).toModuleIso) fun _ _ _ ↦ rfl

/-- The direct image of a K-flat complex of quasi-coherent sheaves along a flat affine morphism is
one. -/
theorem isKFlatQuasicoherent_pushforward [Flat f] [IsAffineHom f]
    {K : CochainComplex U.Modules ℤ} (hK : isKFlatQuasicoherent U K) :
    isKFlatQuasicoherent X (((pushforward f).mapHomologicalComplex _).obj K) := by
  refine ⟨fun n ↦ ?_, fun V hV ↦ ?_⟩
  · have : (K.X n).IsQuasicoherent := hK.1 n
    exact isQuasicoherent_pushforward_obj f
  · have h := f.flat_appLE hV (hV.preimage f) le_rfl
    rw [f.appLE_eq_app] at h
    exact ((hK.2 _ (hV.preimage f)).restrictScalars h).of_iso
      (sectionsComplexPushforwardIso f V K).symm

variable [Flat f] [IsAffineHom f]

/-- The direct image of K-flat complexes of quasi-coherent sheaves along a flat affine
morphism. -/
def kFlatPushforward :
    (isKFlatQuasicoherent U).FullSubcategory ⥤ (isKFlatQuasicoherent X).FullSubcategory :=
  (isKFlatQuasicoherent X).lift
    ((isKFlatQuasicoherent U).ι ⋙ (pushforward f).mapHomologicalComplex (.up ℤ))
    fun K ↦ isKFlatQuasicoherent_pushforward f K.property

/-- Inverse image is left adjoint to direct image on K-flat complexes. -/
def kFlatPullbackPushforwardAdjunction : kFlatPullback f ⊣ kFlatPushforward f :=
  (pullbackPushforwardAdjunction f).mapComplexes.restrictFullyFaithful
    (isKFlatQuasicoherent X).fullyFaithfulι (isKFlatQuasicoherent U).fullyFaithfulι
    ((isKFlatQuasicoherent U).liftCompιIso _ _).symm
    ((isKFlatQuasicoherent X).liftCompιIso _ _).symm

/-- The counit on K-flat complexes is invertible for an open immersion. -/
theorem isIso_kFlatPullbackPushforwardAdjunction_counit [IsOpenImmersion f] :
    IsIso (kFlatPullbackPushforwardAdjunction f).counit := by
  have : (kFlatPushforward f).Full := inferInstanceAs ((isKFlatQuasicoherent X).lift
    ((isKFlatQuasicoherent U).ι ⋙ (pushforward f).mapHomologicalComplex (.up ℤ)) _).Full
  have : (kFlatPushforward f).Faithful := inferInstanceAs ((isKFlatQuasicoherent X).lift
    ((isKFlatQuasicoherent U).ι ⋙ (pushforward f).mapHomologicalComplex (.up ℤ)) _).Faithful
  infer_instance

omit [Flat f] [IsAffineHom f] in
/-- Inverse image preserves quasi-isomorphisms of K-flat complexes. -/
theorem kFlatQuasiIso_map_kFlatPullback :
    kFlatQuasiIso X ≤ (kFlatQuasiIso U).inverseImage (kFlatPullback f) :=
  fun K L φ hφ ↦ have : QuasiIso φ.hom := hφ; quasiIso_pullback f K.property L.property φ.hom

/-- Direct image along a flat affine morphism preserves quasi-isomorphisms of K-flat complexes. -/
theorem kFlatQuasiIso_map_kFlatPushforward :
    kFlatQuasiIso U ≤ (kFlatQuasiIso X).inverseImage (kFlatPushforward f) := by
  intro K L φ hφ
  let ψ : liftQuasicoherent K.obj K.property.1 ⟶ liftQuasicoherent L.obj L.property.1 :=
    { f := fun n ↦ (qcProp U).homMk (φ.hom.f n)
      comm' := fun i j _ ↦ InducedCategory.hom_ext (φ.hom.comm i j) }
  have : QuasiIso ψ := (quasiIso_qc_iff ψ).2 (hφ :)
  exact ((quasiIso_qc_iff _).1 (quasiIso_map_pushforward_of_isAffineHom f ψ) :)

section BaseChange

variable {X' U' : Scheme.{u}} {g : X' ⟶ X} {f' : U' ⟶ X'} {g' : U' ⟶ U} [Flat f']
  [IsAffineHom f']

/-- Direct image of K-flat complexes along a flat affine morphism commutes with every change of
base. -/
def kFlatBaseChangeIso (H : IsPullback f' g' g f) :
    kFlatPushforward f ⋙ kFlatPullback g ≅ kFlatPullback g' ⋙ kFlatPushforward f' :=
  mapComplexSquareIso _ _ _ _ (pushforwardBaseChangeMap f g f' g' H.w.symm) fun K n ↦
    haveI : (K.obj.X n).IsQuasicoherent := K.property.1 n
    isIso_pushforwardBaseChangeMap_app H (K.obj.X n)

end BaseChange

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
