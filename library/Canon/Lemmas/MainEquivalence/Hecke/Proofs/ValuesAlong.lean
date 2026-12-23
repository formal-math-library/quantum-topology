import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointsAlong

/-!
# Values at one label along maps of algebras

A sheaf on the curve and a crystal of a kernel have products with values at the points of the affine
Grassmannian.  They are given along maps of algebras.

## Main results

* `SatakeTheory.MainEquivalence.pullbackClass_stepPoint_pointsAlong`: a sheaf on the curve at the
  label of a chain.
* `SatakeTheory.MainEquivalence.exists_pullbackClass_openPoint`: a product at a point of the affine
  Grassmannian over a polynomial ring.
-/

noncomputable section

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral InfinityCat
  SSet
open SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap deRhamMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass pullbackClass_pullbackClass)
open LanglandsStatement.FactorisationOperation (identity)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

section Loops

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Λ Y : Type*} [AddCommGroup Λ]
  [AddCommGroup Y] (D : CellDatum k H ι Λ Y)

/-- Images of products of points of root subgroups. -/
theorem pointsMap_prod_x {A A' : CommAlgCat.{u} k} (φ : A ⟶ A') (y : ι → LaurentSeries A) :
    pointsMap k H (mapCoeffAlgHom φ.hom) (D.lpos.map fun i => D.x i (y i)).prod =
      (D.lpos.map fun i => D.x i (mapCoeffAlgHom φ.hom (y i))).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => D.map_x _ i (y i))

/-- The class of a translated unipotent loop over another algebra. -/
theorem map_loopTorsorClass_unipotent [Algebra.FinitePresentation k H]
    {A A' B S : CommAlgCat.{u} k} {m : B ⟶ A} {p : B ⟶ S} {i : S ⟶ A'} {φ : A ⟶ A'}
    (h : m ≫ φ = p ≫ i) (g : LoopGroup k H B) (y : ι → LaurentSeries A) :
    (torsorGrassmannian (hopfGroup k H)).map φ (loopTorsorClass k H A
      ((pointsMap k H (mapCoeffAlgHom m.hom) g)⁻¹ * (D.lpos.map fun i => D.x i (y i)).prod)) =
    loopTorsorClass k H A'
      ((pointsMap k H (mapCoeffAlgHom i.hom) (pointsMap k H (mapCoeffAlgHom p.hom) g))⁻¹ *
        (D.lpos.map fun i => D.x i (mapCoeffAlgHom φ.hom (y i))).prod) := by
  have h' : pointsMap k H (mapCoeffAlgHom φ.hom) (pointsMap k H (mapCoeffAlgHom m.hom) g) =
      pointsMap k H (mapCoeffAlgHom i.hom) (pointsMap k H (mapCoeffAlgHom p.hom) g) :=
    congrArg (fun f : B ⟶ A' => pointsMap k H (mapCoeffAlgHom f.hom) g) h
  rw [OneLabel.map_loopTorsorClass, map_mul, map_inv, pointsMap_prod_x, h']

end Loops

/-- Sheaves on the curve at an image of a point. -/
theorem pullbackClass_pointsAlong_comp {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {B S R : CommAlgCat.{u} k} (x : testScheme B ⟶ X)
    (p : B ⟶ S) (f : S ⟶ R) (l : SheafClasses (CrystalPoint.schemePrestack X).deRham) :
    pullbackClass (deRhamMap
        (pointsAlong (Z := CrystalPoint.schemePrestack X) ⟨B, x⟩ (p ≫ f))) l =
      pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map f.op)))
        (pullbackClass (deRhamMap (pointsTo (Z := CrystalPoint.schemePrestack X)
          ⟨S, testHom p ≫ x⟩)) l) := by
  let Z := CrystalPoint.schemePrestack X
  let a : Z.obj := ⟨B, x⟩
  let b : Z.obj := ⟨S, testHom p ≫ x⟩
  let m : (BasedFunctor.id Z.toBasedCategory).obj a ⟶ (BasedFunctor.id Z.toBasedCategory).obj b :=
    CategoryOfElements.homMk a b p rfl
  obtain ⟨α⟩ := nonempty_pointsAlong_natTrans (Z := Z) (Z' := Z) (G := .id _) (G' := .id _) (a := a)
    (b := b) (m := m) (g := p) (f' := f) (.map m) rfl
  exact (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) l).trans
    ((congrArg (pullbackClass · l) (deRhamMap_comp (ofFunctorMap (coyoneda.map f.op))
      (pointsTo (Z := Z) ⟨S, testHom p ≫ x⟩))).trans (pullbackClass_pullbackClass ..).symm)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **Sheaves on the curve at the label of a chain** are those at a point that the label comes
from. -/
theorem pullbackClass_stepPoint_pointsAlong {b : (localFibre hL (identity (heckeColour.{u} 0))).obj}
    {B R : CommAlgCat.{u} k} {x : testScheme B ⟶ X}
    {g : B ⟶ (localFibre hL (identity (heckeColour.{u} 0))).p.obj b}
    (hg : testHom g ≫ x = LocalHecke.labelPoint hL (0 : Fin 1) b)
    {χ : (localFibre hL (identity (heckeColour.{u} 0))).p.obj b ⟶ R} {f : B ⟶ R} (h : g ≫ χ = f)
    (l : SheafClasses (CrystalPoint.schemePrestack X).deRham) :
    pullbackClass (deRhamMap (pointsAlong b χ)) (pullbackClass (deRhamMap (stepPoint hL)) l) =
      pullbackClass (deRhamMap (pointsAlong (Z := CrystalPoint.schemePrestack X) ⟨B, x⟩ f)) l := by
  let Z := CrystalPoint.schemePrestack X
  let a : Z.obj := ⟨B, x⟩
  let m : (BasedFunctor.id Z.toBasedCategory).obj a ⟶ (stepPoint hL).obj b :=
    CategoryOfElements.homMk a ((stepPoint hL).obj b) g hg
  obtain ⟨α⟩ := nonempty_pointsAlong_natTrans (Z := Z) (G := .id _) (G' := stepPoint hL) (a := a)
    (b := b) (m := m) (g := g) (f' := χ) (.map m) h
  exact ((congrArg (pullbackClass · l) (deRhamMap_comp _ _)).trans
    (pullbackClass_pullbackClass ..).symm).symm.trans
      (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) l).symm

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  [Algebra.FinitePresentation k H] (hH : IsReductive k H) (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {V : ρ.SatakeCategory P}
  (hJ : HasWindowsOf hL hH 𝒜 F hρ C J V) {U : X.left.Opens} {t : Γ(X.left, U)}
  (hU : IsAffineOpen U) (ht : IsCoordinate X.hom t)
  {I Λ' Y : Type*} [AddCommGroup Λ'] [AddCommGroup Y] {D : CellDatum k H I Λ' Y}
  {S : CommAlgCat.{u} k} [Algebra.Smooth k S] [IsDomain S] {σ : Type u} [Finite σ]

include hJ

/-- **The values of a kernel at one label** over polynomial rings, along maps. -/
theorem exists_pullbackClass_pointsAlong {A : CommAlgCat.{u} k}
    (i : CommAlgCat.of k (MvPolynomial σ S) ≅ A) {f : S ⟶ A}
    (hf : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ i.hom = f) {x : testScheme S ⟶ X}
    {g : LoopGroup k H S} {y : I → LaurentSeries A} {b : (openGrassmannian H U).obj}
    {ψ : A ⟶ (openGrassmannian H U).p.obj b} [IsIso ψ]
    (hx : ∀ l, b.obj.obj.point.chain.points l = testHom (f ≫ ψ) ≫ x)
    (hb : (movingClass hU ht).cls b = (torsorGrassmannian (hopfGroup k H)).map ψ
      (loopTorsorClass k H A ((pointsMap k H (mapCoeffAlgHom f.hom) g)⁻¹ *
        (D.lpos.map fun i => D.x i (y i)).prod))) :
    ∃ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (_ : IsDomain S') (p : S ⟶ S')
      (_ : Function.Injective p.hom), ∀ {R : CommAlgCat.{u} k}
        (χ : (openGrassmannian H U).p.obj b ⟶ R) {f' : S' ⟶ R} {ψ' : A ⟶ R} (_ : ψ ≫ χ = ψ')
        (_ : f ≫ ψ' = p ≫ f'),
          pullbackClass (deRhamMap (pointsAlong (openPointChain hL b) χ)) (sheafClass J.as.as) =
            toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
              ⟨_, ![pointsMap k H (mapCoeffAlgHom (p ≫ f').hom) g, pointsMap k H
                (mapCoeffAlgHom ψ'.hom) (D.lpos.map fun i => D.x i (y i)).prod]⟩))).obj
                  (satakeKernel C V)) := by
  obtain ⟨S', _, _, p, hp, h⟩ := exists_forall_pullbackClass_eq_satakeKernel hL hH 𝒜 F hρ C hJ hU ht
    i hf hx hb
  refine ⟨S', inferInstance, inferInstance, p, hp, fun {R} χ {f' ψ'} hψ hf' => ?_⟩
  obtain ⟨b', m, hm⟩ := (openGrassmannian H U).exists_lift b χ
  obtain rfl := IsHomLift.codomain_eq (openGrassmannian H U).p χ m
  have hm' : (openGrassmannian H U).p.map m = χ := (IsHomLift.eq_of_isHomLift ..).symm
  have hm₂ : (localFibre hL (identity (heckeColour.{u} 0))).p.IsHomLift χ
      ((grassmannianChains hL 0).map m.hom) :=
    BasedFunctor.preserves_isHomLift ((openGrassmannianι H U).comp (grassmannianChains hL 0)) χ m
  obtain ⟨α⟩ := nonempty_pointsAlong_pointsTo_natTrans (G := .id _) (G' := .id _)
    (a := openPointChain hL b) (b := openPointChain hL b')
    (f := χ) (m := (grassmannianChains hL 0).map m.hom) hm₂
  have h₁ := (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) (sheafClass J.as.as)).symm
  have h₂ := h m (hm' ▸ hψ) hf'
  exact h₁.symm.trans h₂

/-- **The value at a point of the affine Grassmannian** over polynomial rings of the product of a
kernel with a sheaf on the curve. -/
theorem exists_pullbackClass_openPoint {A' : CommAlgCat.{u} k}
    (ε : CommAlgCat.of k (MvPolynomial σ S) ≅ A') {i : S ⟶ A'}
    (hi : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ ε.hom = i) {B A : CommAlgCat.{u} k}
    {m : B ⟶ A} {φ : A ⟶ A'} {p : B ⟶ S} (hp : m ≫ φ = p ≫ i) {x : testScheme B ⟶ X}
    {g : LoopGroup k H B} {y : I → LaurentSeries A} {b : (openGrassmannian H U).obj}
    {θ : A' ⟶ (openGrassmannian H U).p.obj b} [IsIso θ] {ψ : A ⟶ (openGrassmannian H U).p.obj b}
    (hψ : φ ≫ θ = ψ) (hx : ∀ l, b.obj.obj.point.chain.points l = testHom (m ≫ ψ) ≫ x)
    (hb : (movingClass hU ht).cls b = (torsorGrassmannian (hopfGroup k H)).map ψ
      (loopTorsorClass k H A ((pointsMap k H (mapCoeffAlgHom m.hom) g)⁻¹ *
        (D.lpos.map fun i => D.x i (y i)).prod)))
    (l : SheafClasses (CrystalPoint.schemePrestack X).deRham) :
    ∃ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (_ : IsDomain S') (p' : S ⟶ S')
      (_ : Function.Injective p'.hom), ∀ {R : CommAlgCat.{u} k}
        (χ : (openGrassmannian H U).p.obj b ⟶ R) {f : S' ⟶ R} {ω : A ⟶ R} {ω' : B ⟶ R}
        (_ : ψ ≫ χ = ω) (_ : m ≫ ω = ω') (_ : i ≫ θ ≫ χ = p' ≫ f),
          pullbackClass (deRhamMap (pointsAlong (openPointChain hL b) χ))
              (pullbackClass (deRhamMap (stepPoint hL)) l * sheafClass J.as.as) =
            pullbackClass (deRhamMap
              (pointsAlong (Z := CrystalPoint.schemePrestack X) ⟨B, x⟩ ω')) l *
            (toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
              ⟨_, ![pointsMap k H (mapCoeffAlgHom ω'.hom) g, pointsMap k H (mapCoeffAlgHom ω.hom)
                  (D.lpos.map fun i => D.x i (y i)).prod]⟩))).obj (satakeKernel C V)) :
              SheafClasses (ofFunctor (coyoneda.obj (op R))).deRham) := by
  have h₁ : m ≫ ψ = p ≫ i ≫ θ := by
    rw [← hψ, ← Category.assoc m, hp, Category.assoc]
  have hx' (l) : b.obj.obj.point.chain.points l = testHom (i ≫ θ) ≫ testHom p ≫ x :=
    (hx l).trans ((congrArg (testHom · ≫ x) h₁).trans ((congrArg (· ≫ x)
      (PuncturedDiscData.testHom_comp p (i ≫ θ))).trans (Category.assoc _ _ _)))
  have hb' := hb.trans ((congrArg (fun f => (torsorGrassmannian (hopfGroup k H)).map f _)
    hψ.symm).trans ((Functor.map_comp_apply _ φ θ _).trans
      (congrArg _ (map_loopTorsorClass_unipotent D hp g y))))
  obtain ⟨S', _, _, p', hp', hS⟩ := exists_pullbackClass_pointsAlong hL hH 𝒜 F hρ C hJ hU ht ε hi
    hx' hb'
  refine ⟨S', inferInstance, inferInstance, p', hp', fun {R} χ {f ω ω'} hω hω' hf => ?_⟩
  refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · refine pullbackClass_stepPoint_pointsAlong hL (b := openPointChain hL b) (g := m ≫ ψ)
      (hx (FactorisationOperation.labelMap (eqToHom b.obj.obj.operation_eq) (0 : Fin 1))).symm ?_ l
    exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) hω).trans hω')
  · have h₂ : φ ≫ θ ≫ χ = ω := by rw [← hω, ← hψ, Category.assoc]
    have h₃ : p ≫ p' ≫ f = ω' := by rw [← hf, ← reassoc_of% hp, h₂, hω']
    have h₄ : pointsMap k H (mapCoeffAlgHom (p' ≫ f).hom) (pointsMap k H (mapCoeffAlgHom p.hom) g) =
        pointsMap k H (mapCoeffAlgHom ω'.hom) g :=
      congrArg (fun f : B ⟶ R => pointsMap k H (mapCoeffAlgHom f.hom) g) h₃
    have h₅ : pointsMap k H (mapCoeffAlgHom (θ ≫ χ).hom)
        (D.lpos.map fun i => D.x i (mapCoeffAlgHom φ.hom (y i))).prod =
          pointsMap k H (mapCoeffAlgHom ω.hom) (D.lpos.map fun i => D.x i (y i)).prod := by
      rw [← pointsMap_prod_x]
      exact congrArg (fun f : A ⟶ R => pointsMap k H (mapCoeffAlgHom f.hom) _) h₂
    refine (hS χ rfl hf).trans ?_
    rw [h₄, h₅]
    rfl

end SatakeTheory.MainEquivalence

end
