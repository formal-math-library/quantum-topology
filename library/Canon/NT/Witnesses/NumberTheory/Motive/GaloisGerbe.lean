import Canon.NumberTheory.Motive.GaloisGerbe
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

noncomputable section

namespace NT.Witnesses.NumberTheory.Motive.GaloisGerbe

section General

variable {F : Type u} [Field F] (L : Type u) [Field L] [Algebra F L]
  {G₁ G₂ : CommAlgCat.{u} F ⥤ GrpCat.{u}}

/-- A morphism `η : G₁ ⟶ G₂` of group functors commutes with the action of `Aut_F(L)`. -/
theorem galoisAut_natural (η : G₁ ⟶ G₂) (σ : L ≃ₐ[F] L) (g : G₁.obj (.of F L)) :
    (η.app _).hom (AlgebraicGroup.galoisAut L G₁ σ g) =
      AlgebraicGroup.galoisAut L G₂ σ ((η.app _).hom g) :=
  ConcreteCategory.congr_hom (η.naturality (CommAlgCat.isoMk σ).hom) g

/-- The homomorphism `E_{G₁} → E_{G₂}` of split affine extensions induced by `η : G₁ ⟶ G₂`. -/
def splitMap (η : G₁ ⟶ G₂) : (AffineExtension.split L G₁).toGaloisGroupExtension.Hom
    (AffineExtension.split L G₂).toGaloisGroupExtension where
  toMonoidHom := SemidirectProduct.map (η.app _).hom (MonoidHom.id _)
    (fun σ => MonoidHom.ext fun g => galoisAut_natural L η σ g)
  kerHom := fun R _ _ _ _ => (η.app (.of F R)).hom
  kerHom_natural := fun _ _ _ _ _ _ _ _ _ _ f g =>
    ConcreteCategory.congr_hom (η.naturality (CommAlgCat.ofHom (f.restrictScalars F))) g
  comm_inl g := SemidirectProduct.map_inl _ _ _ g
  comm_rightHom _ := rfl

variable {L}

/-- The conjugate `ad(g) ∘ φ` of a homomorphism of extensions by `g ∈ G₂(L)`. -/
def conjHom {E₁ : GaloisGroupExtension L G₁} {E₂ : GaloisGroupExtension L G₂} (φ : E₁.Hom E₂)
    (g : G₂.obj (.of F L)) : E₁.Hom E₂ where
  toMonoidHom := (MulAut.conj (E₂.seq.inl g)).toMonoidHom.comp φ.toMonoidHom
  kerHom := fun R _ _ _ _ => (MulAut.conj ((G₂.map (CommAlgCat.ofHom
    ((Algebra.ofId L R).restrictScalars F))).hom g)).toMonoidHom.comp (φ.kerHom R)
  kerHom_natural := by
    intro R S _ _ _ _ _ _ _ _ f x
    have hc : CommAlgCat.ofHom ((Algebra.ofId L R).restrictScalars F) ≫
        CommAlgCat.ofHom (f.restrictScalars F) =
        CommAlgCat.ofHom ((Algebra.ofId L S).restrictScalars F) :=
      CommAlgCat.hom_ext (AlgHom.ext fun y => f.commutes y)
    have key : (G₂.map (CommAlgCat.ofHom (f.restrictScalars F))).hom
        ((G₂.map (CommAlgCat.ofHom ((Algebra.ofId L R).restrictScalars F))).hom g) =
        (G₂.map (CommAlgCat.ofHom ((Algebra.ofId L S).restrictScalars F))).hom g := by
      rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← G₂.map_comp, hc]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      φ.kerHom_natural, map_mul, map_inv, key]
  comm_inl := by
    intro x
    have hid : CommAlgCat.ofHom ((Algebra.ofId L L).restrictScalars F) = 𝟙 (CommAlgCat.of F L) :=
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, φ.comm_inl,
      map_mul, map_inv, hid, G₂.map_id, GrpCat.hom_id, MonoidHom.id_apply]
  comm_rightHom := by
    intro e
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
      map_inv, GroupExtension.rightHom_inl, φ.comm_rightHom, one_mul, inv_one, mul_one]

/-- The 2-cell `φ → ad(g) ∘ φ` given by `g`. -/
def conjTwoCell {E₁ : GaloisGroupExtension L G₁} {E₂ : GaloisGroupExtension L G₂}
    (φ : E₁.Hom E₂) (g : G₂.obj (.of F L)) : φ.TwoCell (conjHom φ g) :=
  ⟨g, fun _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end General

section Complex

/-- The Deligne torus `𝕊 = Res_{ℂ/ℝ} 𝔾_m`, `A ↦ (ℂ ⊗_ℝ A)ˣ`, as a group functor. -/
abbrev deligneTorus : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} :=
  AlgebraicTorus.weilRestrictionGm ℂ ⋙ forget₂ CommGrpCat GrpCat

/-- The regular representation `h : 𝕊 → GL(V)`, `V = ℂ` as a real plane: `z` acts on `V` by
multiplication, `(ℂ ⊗_ℝ A)ˣ → (End_ℝ ℂ ⊗_ℝ A)ˣ`. -/
def regularRep : deligneTorus ⟶ AlgebraicGroup.generalLinear (F := ℝ) ℂ where
  app A := GrpCat.ofHom (Units.map (Algebra.TensorProduct.map (Algebra.lmul ℝ ℂ)
    (AlgHom.id ℝ A) : ℂ ⊗[ℝ] A →* Module.End ℝ ℂ ⊗[ℝ] A))
  naturality A B f := by
    have h : (Algebra.TensorProduct.map (Algebra.lmul ℝ ℂ) (AlgHom.id ℝ B)).comp
        (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f.hom) =
        (Algebra.TensorProduct.map (AlgHom.id ℝ (Module.End ℝ ℂ)) f.hom).comp
          (Algebra.TensorProduct.map (Algebra.lmul ℝ ℂ) (AlgHom.id ℝ A)) := by
      rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
        AlgHom.id_comp, AlgHom.comp_id, AlgHom.id_comp]
    exact GrpCat.hom_ext (MonoidHom.ext fun x =>
      Units.ext (DFunLike.congr_fun h (Units.val (α := ℂ ⊗[ℝ] A) x)))

/-- Complex conjugation `c ⊗ 1 ∈ GL(V)(ℂ)`, `V = ℂ` as a real plane. -/
def complexConjUnit : (AlgebraicGroup.generalLinear (F := ℝ) ℂ).obj (.of ℝ ℂ) :=
  Units.map (Algebra.TensorProduct.includeLeft :
      Module.End ℝ ℂ →ₐ[ℝ] Module.End ℝ ℂ ⊗[ℝ] ℂ).toMonoidHom
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ ℂ).symm Complex.conjAe.toLinearEquiv)

/-- The split affine extension `E_𝕊 = 𝕊(ℂ) ⋊ Gal(ℂ/ℝ)` of the Deligne torus, as an extension of
`Gal(ℂ/ℝ)` inducing the natural action. -/
def deligneTorusExtension : GaloisGroupExtension ℂ deligneTorus :=
  (AffineExtension.split ℂ deligneTorus).toGaloisGroupExtension

/-- The split affine extension `E_V = GL(V)(ℂ) ⋊ Gal(ℂ/ℝ)`, `V = ℂ` as a real plane. -/
def splitGLPlane : AffineExtension ℂ (AlgebraicGroup.generalLinear (F := ℝ) ℂ) :=
  AffineExtension.splitGL ℂ ℂ

/-- The homomorphism `E_𝕊 → E_V` of affine extensions induced by the regular representation
`h : 𝕊 → GL(V)`, `V = ℂ`. -/
def regularRepHom : (AffineExtension.split ℂ deligneTorus).toGaloisGroupExtension.Hom
    (AffineExtension.splitGL ℂ ℂ).toGaloisGroupExtension :=
  splitMap ℂ regularRep

/-- The 2-cell `h → ad(c) ∘ h` between the homomorphism `E_𝕊 → E_V` of the regular representation
and its conjugate by complex conjugation `c ∈ GL(V)(ℂ)`. -/
def regularRepTwoCell : regularRepHom.TwoCell (conjHom regularRepHom complexConjUnit) :=
  conjTwoCell regularRepHom complexConjUnit

/-- Squaring `t ↦ t²` on `𝕊`. -/
def deligneSquare : AlgebraicTorus.weilRestrictionGm (F := ℝ) ℂ ⟶
    AlgebraicTorus.weilRestrictionGm ℂ where
  app _ := CommGrpCat.ofHom (powMonoidHom 2)
  naturality _ _ _ := CommGrpCat.hom_ext (MonoidHom.ext fun x => (map_pow _ x 2).symm)

/-- The cofiltered tower `⋯ → 𝕊 → 𝕊 → 𝕊` of tori with transition maps `t ↦ t²`. -/
def squaringTower : ℕᵒᵖ ⥤ (CommAlgCat.{0} ℝ ⥤ CommGrpCat.{0}) :=
  Functor.ofOpSequence (X := fun _ => AlgebraicTorus.weilRestrictionGm ℂ) fun _ => deligneSquare

/-- The split extension `T(ℂ) ⋊ Gal(ℂ/ℝ)` with protorus kernel `T = lim_← (⋯ → 𝕊 → 𝕊)`
(`t ↦ t²`, the limit cone of the tower): each push-out to a stage `𝕊` maps to `E_𝕊`. -/
def squaringProtorusExtension : ProtorusAffineExtension ℂ (limit.cone squaringTower) where
  toGaloisGroupExtension := (AffineExtension.split ℂ
    ((limit.cone squaringTower).pt ⋙ forget₂ CommGrpCat GrpCat)).toGaloisGroupExtension
  pushout_affine j := ⟨AffineExtension.split ℂ _, (splitMap ℂ (Functor.whiskerRight
    ((limit.cone squaringTower).π.app j) (forget₂ CommGrpCat GrpCat))).toMonoidHom,
    fun t => (splitMap ℂ _).comm_inl t, fun _ => rfl⟩

end Complex

end NT.Witnesses.NumberTheory.Motive.GaloisGerbe
