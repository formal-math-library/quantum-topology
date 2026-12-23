/-
A wall equivalence alone does not make a surface defect dual to a bimodule category.
-/
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.StrongFrobenius.Regular
import Canon.Lemmas.TensorCat.SurfaceDefectModels
import Canon.Lemmas.TensorCat.SurfaceDefects.DualDefect
import Canon.Lemmas.TensorCat.TCSep.RegularActCenterIso
import Canon.TensorCat.SurfaceDefects.Defect

/-!
# Duality of surface defects sees the trivialisation

For the regular bimodule category of `A`, the canonical functor sends `(z, 1)` and `(1, z)` to
isomorphic endofunctors, by the half-braiding of `z`. Hence a defect twisted by a braided
autoequivalence `σ` of the centre of `A` is dual to the regular bimodule category only if `σ`
fixes the underlying object of every central object up to isomorphism.

* `TensorCat.FinBimodCat.nonempty_oppositeEndCentreFunctor_left_right_iso`: that isomorphism.
* `TensorCat.SurfaceDefect.precompLeft`: a defect twisted by a braided autoequivalence on the
  first factor.
* `TensorCat.SurfaceDefect.nonempty_iso_of_isDualOf_precompLeft`: the obstruction.
* `TensorCat.SurfaceDefect.exists_wall_equivalence_not_isDualOf`: a defect whose wall is linearly
  monoidally equivalent to the endofunctors of a regular bimodule category and which is not dual
  to it.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace FinBimodCat

variable {k : Type w} [Field k]

/-- An isomorphism of bimodule endofunctors gives isomorphisms of their values. -/
theorem nonempty_iso_app {A B : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
    {F G : M.oppositeEndCat.carrier} (i : F ≅ G) (m : M.carrier) :
    Nonempty (((oppositeEndCat.toHom M).obj F).toFunctor.obj m ≅
      ((oppositeEndCat.toHom M).obj G).toFunctor.obj m) :=
  let j := (oppositeEndCat.toHom M).mapIso i
  ⟨⟨j.hom.1.app m, j.inv.1.app m, congrArg (fun θ => θ.1.app m) j.hom_inv_id,
    congrArg (fun θ => θ.1.app m) j.inv_hom_id⟩⟩

variable (A : FinTensorCat.{w, v, u} k)

/-- For the regular bimodule category the canonical functor sends `(z, 1)` and `(1, z)` to
isomorphic endofunctors. -/
theorem nonempty_oppositeEndCentreFunctor_left_right_iso (z : DrinfeldCenter A.carrier) :
    Nonempty ((DrinfeldCenter.forget (regular A).oppositeEndCat).obj
        ((regular A).oppositeEndCentreFunctor.obj (z, 𝟙_ (DrinfeldCenter A.carrier))) ≅
      (DrinfeldCenter.forget (regular A).oppositeEndCat).obj
        ((regular A).oppositeEndCentreFunctor.obj (𝟙_ (DrinfeldCenter A.carrier), z))) := by
  let L := (regular A).leftCentreFunctor
  let R := (regular A).rightCentreFunctor
  let Φ := DrinfeldCenter.forget (regular A).oppositeEndCat
  let i : Φ.obj (L.obj z) ≅ Φ.obj (R.obj z) := regularActCenterIso A z
  exact ⟨Φ.mapIso (whiskerLeftIso (L.obj z) (Functor.Monoidal.εIso R).symm ≪≫ ρ_ (L.obj z)) ≪≫
    i ≪≫ Φ.mapIso ((λ_ (R.obj z)).symm ≪≫
      whiskerRightIso (Functor.Monoidal.εIso L) (R.obj z))⟩

/-- Evaluated at the unit, the endofunctor of the left image of a central object is its
underlying object. -/
theorem nonempty_iso_of_left_iso {y z : DrinfeldCenter A.carrier}
    (i : (DrinfeldCenter.forget (regular A).oppositeEndCat).obj
        ((regular A).oppositeEndCentreFunctor.obj (y, 𝟙_ (DrinfeldCenter A.carrier))) ≅
      (DrinfeldCenter.forget (regular A).oppositeEndCat).obj
        ((regular A).oppositeEndCentreFunctor.obj (z, 𝟙_ (DrinfeldCenter A.carrier)))) :
    Nonempty ((DrinfeldCenter.forget A.carrier).obj y ≅
      (DrinfeldCenter.forget A.carrier).obj z) := by
  let L := (regular A).leftCentreFunctor
  let R := (regular A).rightCentreFunctor
  let Φ := DrinfeldCenter.forget (regular A).oppositeEndCat
  let j : ∀ x : DrinfeldCenter A.carrier, Φ.obj
      ((regular A).oppositeEndCentreFunctor.obj (x, 𝟙_ _)) ≅ Φ.obj (L.obj x) :=
    fun x => Φ.mapIso (whiskerLeftIso (L.obj x) (Functor.Monoidal.εIso R).symm ≪≫ ρ_ (L.obj x))
  obtain ⟨e⟩ := nonempty_iso_app ((j y).symm ≪≫ i ≪≫ j z) (𝟙_ A.carrier)
  exact ⟨(ρ_ ((DrinfeldCenter.forget A.carrier).obj y)).symm ≪≫ e ≪≫
    ρ_ ((DrinfeldCenter.forget A.carrier).obj z)⟩

/-- The regular bimodule category of a fusion category is indecomposable. -/
theorem isIndecomposable_regular_of_isFusion [IsFusion k A.carrier] :
    (regular A).IsIndecomposable :=
  have h : IsIndecomposableAction A.carrier A.carrier := isIndecomposableAction_regular k A.carrier
  ⟨h.1, fun P Q hP _ hQ _ => h.2 P Q hP hQ⟩

end FinBimodCat

namespace SurfaceDefect

variable {k : Type w} [Field k]

/-- A surface defect twisted by a braided autoequivalence of the first factor. -/
def precompLeft {A B : FinTensorCat.{w, v, u} k}
    (S : SurfaceDefect.{w, v, u} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier))
    (σ : DrinfeldCenter A.carrier ⥤ DrinfeldCenter A.carrier) [σ.Braided] [σ.Additive]
    [σ.Linear k] [σ.IsEquivalence] :
    SurfaceDefect.{w, v, u} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier) where
  wall := S.wall
  isFusion := S.isFusion
  functor := σ.prod (𝟭 (DrinfeldCenter B.carrier)) ⋙ S.functor
  monoidal := inferInstanceAs (σ.prod (𝟭 (DrinfeldCenter B.carrier)) ⋙ S.functor).Monoidal
  isDeligneProduct := by
    obtain ⟨p, l, hi, h⟩ := S.isDeligneProduct
    exact ⟨p, l, hi, IsDeligneProduct.prod_comp k h σ (𝟭 _)⟩
  isProdBraided := by
    intro X X' Y Y'
    have h := @SurfaceDefect.isProdBraided k _ _ _ _ _ _ _ _ _ _ _ _ _ S
      (σ.obj X) (σ.obj X') Y Y'
    have hσ := Functor.LaxBraided.braided (F := σ) X X'
    let T := S.functor
    change (μ T (σ.obj X, Y) (σ.obj X', Y') ≫ T.map (Prod.mkHom (μ σ X X') (𝟙 (Y ⊗ Y')))) ≫
        T.map (Prod.mkHom (σ.map (β_ X X').hom) (β_ Y' Y).inv) =
      (β_ (T.obj (σ.obj X, Y)) (T.obj (σ.obj X', Y'))).hom ≫
        μ T (σ.obj X', Y') (σ.obj X, Y) ≫ T.map (Prod.mkHom (μ σ X' X) (𝟙 (Y' ⊗ Y)))
    rw [Category.assoc, ← T.map_comp, ← reassoc_of% h, ← T.map_comp]
    exact congrArg (fun f => μ T (σ.obj X, Y) (σ.obj X', Y') ≫ T.map f)
      (Prod.ext hσ ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- If a defect and its twist by `σ` are both dual to the regular bimodule category, `σ` fixes
the underlying object of every central object up to isomorphism. -/
theorem nonempty_iso_of_isDualOf_precompLeft {A : FinTensorCat.{w, v, u} k}
    {S : SurfaceDefect.{w, v, u} k (DrinfeldCenter A.carrier) (DrinfeldCenter A.carrier)}
    (hS : S.IsDualOf (FinBimodCat.regular A))
    (σ : DrinfeldCenter A.carrier ⥤ DrinfeldCenter A.carrier) [σ.Braided] [σ.Additive]
    [σ.Linear k] [σ.IsEquivalence]
    (hT : (S.precompLeft σ).IsDualOf (FinBimodCat.regular A)) (z : DrinfeldCenter A.carrier) :
    Nonempty ((DrinfeldCenter.forget A.carrier).obj (σ.obj z) ≅
      (DrinfeldCenter.forget A.carrier).obj z) := by
  obtain ⟨E, _, _, -, -, e, -⟩ := hS
  obtain ⟨E', _, _, hE', -, e', -⟩ := hT
  let E₁ : S.wall.carrier ⥤ (FinBimodCat.regular A).oppositeEndCat := E'
  have : E₁.IsEquivalence := hE'
  obtain ⟨w⟩ := FinBimodCat.nonempty_oppositeEndCentreFunctor_left_right_iso A z
  let Ψ := DrinfeldCenter.forget S.wall.carrier
  let one : DrinfeldCenter A.carrier := 𝟙_ _
  let i : Ψ.obj (S.functor.obj (σ.obj z, one)) ≅ Ψ.obj (S.functor.obj (one, z)) :=
    E₁.preimageIso (e'.app (z, one) ≪≫ w ≪≫ (e'.app (one, z)).symm) ≪≫
      Ψ.mapIso (S.functor.mapIso (Iso.prod (Functor.Monoidal.εIso σ).symm (Iso.refl z)))
  exact FinBimodCat.nonempty_iso_of_left_iso A
    ((e.app (σ.obj z, one)).symm ≪≫ E.mapIso i ≪≫ e.app (one, z) ≪≫ w.symm)

/-- There is a defect between two copies of a Drinfeld centre whose wall is linearly monoidally
equivalent to the endofunctors of the regular bimodule category and which is not dual to it. -/
theorem exists_wall_equivalence_not_isDualOf :
    ∃ (A : FinTensorCat.{0, 0, 0} ℂ)
      (S : SurfaceDefect.{0, 0, 0} ℂ (DrinfeldCenter A.carrier) (DrinfeldCenter A.carrier)),
      (∃ (E : S.wall.carrier ⥤ (FinBimodCat.regular A).oppositeEndCat) (_ : E.Monoidal)
        (_ : E.Additive), E.IsEquivalence ∧ E.Linear ℂ) ∧
      ¬ S.IsDualOf (FinBimodCat.regular A) := by
  obtain ⟨D₀, hCat, hP, hL, hMon, hF, hT⟩ :=
    exists_small_isFusion_isTensorEquivalent.{0, 0, 0} ℂ SurfaceDefectModels.three.carrier
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  let A : FinTensorCat.{0, 0, 0} ℂ :=
    { carrier := D₀
      isFiniteAbelian := IsMultifusion.toIsFiniteAbelian
      tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid ℂ D₀ hF.rigid
      rigid := hF.rigid }
  have : IsFusion ℂ A.carrier := hF
  obtain ⟨G, hGm, hGa, hGl⟩ := (isTensorEquivalent_iff ℂ _ _).1
    (show IsTensorEquivalent ℂ A.carrier SurfaceDefectModels.three.carrier from hT)
  let _ := hGm
  let _ := G.inverseMonoidal
  have := isMonoidal_inverseMonoidal G
  have := hGa
  have := hGl
  have : G.inverse.Additive := G.inverse_additive
  have : G.inverse.Linear ℂ := G.inverseLinear ℂ
  let τ : A.carrier ⥤ A.carrier := G.functor ⋙ SurfaceDefectModels.conj ⋙ G.inverse
  let τm : τ.Monoidal := inferInstance
  have : τ.Additive := inferInstance
  have : τ.Linear ℂ := inferInstance
  have : τ.IsEquivalence := inferInstance
  let ε := τ.asEquivalence
  let _ : ε.functor.Monoidal := τm
  let _ := ε.inverseMonoidal
  have := isMonoidal_inverseMonoidal ε
  have : ε.functor.Additive := ‹τ.Additive›
  have : ε.functor.Linear ℂ := ‹τ.Linear ℂ›
  let σ : DrinfeldCenter A.carrier ⥤ DrinfeldCenter A.carrier := CenterTransport.centerFunctor ε
  let _ : σ.Braided := CenterTransport.centerFunctorBraided ε
  have : σ.IsEquivalence := CenterTransport.centerFunctor_isEquivalence ε
  have hσ : ∀ {X Y : DrinfeldCenter A.carrier} (f : X ⟶ Y),
      (DrinfeldCenter.forget A.carrier).map (σ.map f) =
        ε.functor.map ((DrinfeldCenter.forget A.carrier).map f) := fun _ => rfl
  have hI := DrinfeldCenter.isInherited ℂ A.carrier
  have : σ.Additive := ⟨fun {X Y f g} => (DrinfeldCenter.forget _).map_injective (by
    rw [hσ, hI.1, ε.functor.map_add, hI.1, hσ, hσ]
    rfl)⟩
  have : σ.Linear ℂ := ⟨fun {X Y} f r => (DrinfeldCenter.forget _).map_injective (by
    rw [hσ, hI.2, ε.functor.map_smul, hI.2, hσ]
    rfl)⟩
  have : IsSemisimple (FinBimodCat.regular A).carrier := inferInstanceAs (IsSemisimple A.carrier)
  obtain ⟨S, hS⟩ := (FinBimodCat.isIndecomposable_regular_of_isFusion A).exists_isDualOf
  refine ⟨A, S.precompLeft σ, ?_, fun h => ?_⟩
  · obtain ⟨E, hEm, hEa, hE, hEl, -⟩ := hS
    exact ⟨E, hEm, hEa, hE, hEl⟩
  let H := G.symm
  let _ : H.functor.Monoidal := inferInstanceAs G.inverse.Monoidal
  let z : DrinfeldCenter A.carrier :=
    (CenterTransport.centerFunctor H).obj
      ((DrinfeldCenter.ofBraided SurfaceDefectModels.three.carrier).obj SurfaceDefectModels.gen)
  obtain ⟨i⟩ := nonempty_iso_of_isDualOf_precompLeft hS σ h z
  let j : G.inverse.obj (SurfaceDefectModels.conj.obj
      (G.functor.obj (G.inverse.obj SurfaceDefectModels.gen))) ≅
    G.inverse.obj SurfaceDefectModels.gen := i
  exact SurfaceDefectModels.isEmpty_conj_gen_iso.false
    ((SurfaceDefectModels.conj.mapIso (G.counitIso.app SurfaceDefectModels.gen)).symm ≪≫
      G.inverse.preimageIso j)

end SurfaceDefect

end TensorCat

end
