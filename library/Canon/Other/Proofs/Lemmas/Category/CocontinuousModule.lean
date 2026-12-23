import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory.Module
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Cocontinuous functors out of vector spaces

A vector space is a coproduct of lines. So a natural transformation of cocontinuous linear functors
out of vector spaces is the same thing as a morphism between their values at the line, and one of
bifunctors cocontinuous in each variable is a morphism between their values at two lines. It
follows that the tensor product exhibits vector spaces as their Deligne–Kelly product with
themselves.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.CocontinuousModule

universe u u'

variable {k : Type u} [Field k]

/-- The morphism from the line sending `1` to a vector, linearly in the vector. -/
def point (V : ModuleCat.{u} k) : V →ₗ[k] (ModuleCat.of k k ⟶ V) where
  toFun x := ModuleCat.ofHom (LinearMap.toSpanSingleton k V x)
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

@[simp]
lemma point_apply (V : ModuleCat.{u} k) (x : V) : (point V x).hom 1 = x := by simp [point]

@[simp]
lemma point_comp {V W : ModuleCat.{u} k} (x : V) (g : V ⟶ W) :
    point V x ≫ g = point W (g.hom x) := by
  ext; simp [point]

/-- A vector space is the coproduct of the lines through the vectors of a basis. -/
noncomputable def isColimitPoint (V : ModuleCat.{u} k) {ι : Type u} (b : Module.Basis ι k V) :
    IsColimit (Cofan.mk V fun i ↦ point V (b i)) :=
  Cofan.IsColimit.mk _ (fun s ↦ ModuleCat.ofHom (b.constr k fun i ↦ (s.inj i).hom 1))
    (fun s i ↦ by ext; simp [point, Cofan.inj])
    (fun s m hm ↦ ModuleCat.hom_ext (b.ext fun i ↦ by
      rw [ModuleCat.hom_ofHom, Module.Basis.constr_basis, ← hm i]
      simp [point, Cofan.inj]))

variable {L : Type u'} [Category.{u} L] [Preadditive L] [Linear k L]
  {G G' : ModuleCat.{u} k ⥤ L}

/-- The value of a cocontinuous functor at a vector space is a coproduct of its values at the
line. -/
noncomputable def isColimitMapPoint (hG : IsCocontinuousLinear k G) (V : ModuleCat.{u} k)
    {ι : Type u} (b : Module.Basis ι k V) :
    IsColimit (Cofan.mk (G.obj V) fun i ↦ G.map (point V (b i))) :=
  have := hG.preservesColimits
  isColimitCofanMkObjOfIsColimit G _ _ (isColimitPoint V b)

/-- Transformations out of a cocontinuous functor which agree at the line are equal. -/
lemma natTrans_ext (hG : IsCocontinuousLinear k G) {η θ : G ⟶ G'}
    (h : η.app (ModuleCat.of k k) = θ.app (ModuleCat.of k k)) : η = θ := by
  ext V
  refine Cofan.IsColimit.hom_ext (isColimitMapPoint hG V (Module.Basis.ofVectorSpace k V)) _ _
    fun i ↦ ?_
  simp [η.naturality, θ.naturality, h]

variable (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
  (φ : G.obj (ModuleCat.of k k) ⟶ G'.obj (ModuleCat.of k k))

/-- The component at a vector space of the extension of a morphism of values at the line. -/
noncomputable def extendApp (V : ModuleCat.{u} k) : G.obj V ⟶ G'.obj V :=
  Cofan.IsColimit.desc (isColimitMapPoint hG V (Module.Basis.ofVectorSpace k V)) fun i ↦
    φ ≫ G'.map (point V (Module.Basis.ofVectorSpace k V i))

include hG' in
lemma map_point_extendApp (V : ModuleCat.{u} k) (x : V) :
    G.map (point V x) ≫ extendApp hG φ V = φ ≫ G'.map (point V x) := by
  have := hG.additive; have := hG.linear; have := hG'.additive; have := hG'.linear
  let b := Module.Basis.ofVectorSpace k V
  have h : ((Linear.rightComp k _ (extendApp hG φ V)).comp ((G.mapLinearMap k).comp (point V))) =
      (Linear.leftComp k _ φ).comp ((G'.mapLinearMap k).comp (point V)) :=
    b.ext fun i ↦
      Cofan.IsColimit.fac (isColimitMapPoint hG V b) (fun j ↦ φ ≫ G'.map (point V (b j))) i
  exact LinearMap.congr_fun h x

/-- A morphism of values at the line extends to a natural transformation of cocontinuous linear
functors. -/
noncomputable def extend : G ⟶ G' where
  app := extendApp hG φ
  naturality V W g := by
    refine Cofan.IsColimit.hom_ext (isColimitMapPoint hG V (Module.Basis.ofVectorSpace k V)) _ _
      fun i ↦ ?_
    simp only [Cofan.inj, Cofan.mk_ι_app]
    rw [← G.map_comp_assoc, point_comp, map_point_extendApp hG hG', ← Category.assoc,
      map_point_extendApp hG hG', Category.assoc, ← G'.map_comp, point_comp]

@[simp]
lemma extend_app_line : (extend hG hG' φ).app (ModuleCat.of k k) = φ := by
  have h : point (ModuleCat.of k k) (1 : k) = 𝟙 _ := by ext; simp [point]
  have := map_point_extendApp hG hG' φ (ModuleCat.of k k) (1 : k)
  rwa [h, G.map_id, G'.map_id, Category.id_comp, Category.comp_id] at this

/-- An isomorphism of values at the line extends to an isomorphism of cocontinuous linear
functors. -/
noncomputable def extendIso (e : G.obj (ModuleCat.of k k) ≅ G'.obj (ModuleCat.of k k)) :
    G ≅ G' where
  hom := extend hG hG' e.hom
  inv := extend hG' hG e.inv
  hom_inv_id := natTrans_ext hG (by simp)
  inv_hom_id := natTrans_ext hG' (by simp)

section Bifunctor

variable {B B' : ModuleCat.{u} k ⥤ ModuleCat.{u} k ⥤ L}

/-- Transformations out of a bifunctor cocontinuous in each variable which agree at two lines are
equal. -/
lemma natTrans₂_ext (hB : IsCocontinuousBilinear k B) {η θ : B ⟶ B'}
    (h : (η.app (ModuleCat.of k k)).app (ModuleCat.of k k) =
      (θ.app (ModuleCat.of k k)).app (ModuleCat.of k k)) : η = θ := by
  have hk := natTrans_ext (hB.cocontinuousLinear_left _) h
  ext V W
  have hW := natTrans_ext (hB.cocontinuousLinear_right W)
    (η := ((flipFunctor _ _ _).map η).app W) (θ := ((flipFunctor _ _ _).map θ).app W)
    (congr($(hk).app W))
  exact congr($(hW).app V)

variable (hB : IsCocontinuousBilinear k B) (hB' : IsCocontinuousBilinear k B')
  (ψ : (B.obj (ModuleCat.of k k)).obj (ModuleCat.of k k) ⟶
    (B'.obj (ModuleCat.of k k)).obj (ModuleCat.of k k))

/-- A morphism of values at two lines extends to a transformation in the first variable. -/
noncomputable def extendRight (W : ModuleCat.{u} k) : B.flip.obj W ⟶ B'.flip.obj W :=
  extend (hB.cocontinuousLinear_right W) (hB'.cocontinuousLinear_right W)
    ((extend (hB.cocontinuousLinear_left _) (hB'.cocontinuousLinear_left _) ψ).app W)

/-- A morphism of values at two lines extends to a transformation of bifunctors cocontinuous in
each variable. -/
noncomputable def extend₂ : B ⟶ B' where
  app V :=
    { app W := (extendRight hB hB' ψ W).app V
      naturality W W' g := by
        have : B.flip.map g ≫ extendRight hB hB' ψ W' = extendRight hB hB' ψ W ≫ B'.flip.map g :=
          natTrans_ext (hB.cocontinuousLinear_right W) (by
            simp only [NatTrans.comp_app, extendRight, extend_app_line]
            exact NatTrans.naturality _ g)
        exact congr($(this).app V) }
  naturality V V' f := by
    ext W
    exact (extendRight hB hB' ψ W).naturality f

@[simp]
lemma extend₂_app_line :
    ((extend₂ hB hB' ψ).app (ModuleCat.of k k)).app (ModuleCat.of k k) = ψ := by
  simp [extend₂, extendRight]

/-- An isomorphism of values at two lines extends to an isomorphism of bifunctors cocontinuous in
each variable. -/
noncomputable def extend₂Iso (e : (B.obj (ModuleCat.of k k)).obj (ModuleCat.of k k) ≅
    (B'.obj (ModuleCat.of k k)).obj (ModuleCat.of k k)) : B ≅ B' where
  hom := extend₂ hB hB' e.hom
  inv := extend₂ hB' hB e.inv
  hom_inv_id := natTrans₂_ext hB (by simp)
  inv_hom_id := natTrans₂_ext hB' (by simp)

end Bifunctor

section Product

variable (k)

/-- The tensor product of vector spaces is linear and cocontinuous in each variable. -/
lemma isCocontinuousBilinear_tensor :
    IsCocontinuousBilinear k (curriedTensor (ModuleCat.{u} k)) where
  cocontinuousLinear_left X :=
    ⟨inferInstanceAs (tensorLeft X).Additive, inferInstanceAs ((tensorLeft X).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{u, u} (tensorLeft X))⟩
  cocontinuousLinear_right Y :=
    ⟨inferInstanceAs (tensorRight Y).Additive, inferInstanceAs ((tensorRight Y).Linear k),
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)⟩

/-- Composition with the tensor product is an equivalence onto bifunctors cocontinuous in each
variable. -/
lemma tensor_postcomp_isEquivalence (L : Type u') [Category.{u} L] [Preadditive L] [Linear k L] :
    ((isCocontinuousBilinear_tensor k).postcomp k L).IsEquivalence where
  faithful := ⟨fun {G G'} η θ h ↦ by
    refine ObjectProperty.hom_ext _ (natTrans_ext G.property ?_)
    have h' := congr((($h).hom.app (ModuleCat.of k k)).app (ModuleCat.of k k))
    change η.hom.app (ModuleCat.of k k ⊗ ModuleCat.of k k) =
      θ.hom.app (ModuleCat.of k k ⊗ ModuleCat.of k k) at h'
    rw [← cancel_epi (G.obj.map (λ_ (ModuleCat.of k k)).hom)]
    exact (η.hom.naturality _).trans ((congr($h' ≫ _)).trans (θ.hom.naturality _).symm)⟩
  full := ⟨fun {G G'} τ ↦ by
    let e : ModuleCat.of k k ⊗ ModuleCat.of k k ≅ ModuleCat.of k k := λ_ (ModuleCat.of k k)
    refine ⟨ObjectProperty.homMk (extend G.property G'.property
      (G.obj.map e.inv ≫ (τ.hom.app _).app _ ≫ G'.obj.map e.hom)), ?_⟩
    refine ObjectProperty.hom_ext _ (natTrans₂_ext
      ((isCocontinuousBilinear_tensor k).comp k G.property) ?_)
    change (extend G.property G'.property _).app (ModuleCat.of k k ⊗ ModuleCat.of k k) = _
    have hk := extend_app_line G.property G'.property
      (G.obj.map e.inv ≫ (τ.hom.app _).app _ ≫ G'.obj.map e.hom)
    have hn := (extend G.property G'.property
      (G.obj.map e.inv ≫ (τ.hom.app _).app _ ≫ G'.obj.map e.hom)).naturality e.hom
    refine (cancel_mono (G'.obj.map e.hom)).1 (hn.symm.trans ?_)
    rw [hk, Iso.map_hom_inv_id_assoc]
    rfl⟩
  essSurj := ⟨fun F ↦ ⟨⟨F.obj.obj (ModuleCat.of k k), F.property.cocontinuousLinear_left _⟩,
    ⟨ObjectProperty.isoMk _ (extend₂Iso
      ((isCocontinuousBilinear_tensor k).comp k (F.property.cocontinuousLinear_left _))
      F.property ((F.obj.obj (ModuleCat.of k k)).mapIso (λ_ (ModuleCat.of k k))))⟩⟩⟩

/-- The tensor product exhibits vector spaces as their Deligne–Kelly product with themselves. -/
lemma isDeligneKellyProduct_tensor :
    IsDeligneKellyProduct k (curriedTensor (ModuleCat.{u} k)) where
  isLocallyPresentable := isLocallyPresentable_moduleCat k
  isCocontinuousBilinear := isCocontinuousBilinear_tensor k
  isEquivalence L _ _ _ _ :=
    have := tensor_postcomp_isEquivalence k L
    ((isCocontinuousBilinear_tensor k).postcomp k L).asEquivalence.core.isEquivalence_functor

end Product

end Canon.CocontinuousModule
