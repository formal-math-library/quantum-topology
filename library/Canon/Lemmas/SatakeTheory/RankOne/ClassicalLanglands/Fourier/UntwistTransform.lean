import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.TopForm
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.UntwistQuasiIso

/-!
# Untwisting the total de Rham complex of a complex of induced D-modules

Let `D` be an affine open of `Y` with affine inverse image in `Z` and a monomial presentation.
For any, possibly unbounded, complex `M` of induced D-modules the comparison into the top forms
is a quasi-isomorphism from the sections over `D` of the complex of the `p'^* Mᵃ ⊗ P₀` to the
sections over `ρ⁻¹D` of `DR(p^* M ⊗ P)`.

## Main results

* `ClassicalLanglands.ConnectionAlong.quasiIso_sections_deRhamTopInclusion`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open AlgebraicGeometry.Scheme.Modules (qcProp affineSections)

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Column

universe w

variable {A B B' D : Type*} [Category* A] [Category* B] [Category* B'] [Category* D]
  [HasZeroMorphisms A] [HasZeroMorphisms B] [Preadditive D] {I : A ⥤ B} {J : B ⥤ B'}
  {Φ : B' ⥤ CochainComplex D ℤ} [I.PreservesZeroMorphisms] [(J ⋙ Φ).PreservesZeroMorphisms]
  [∀ K : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)] {T : B ⥤ D} {hT : T.PreservesZeroMorphisms}

/-- A map through sections into the total complex of columns with degrees at most zero is a
quasi-isomorphism if each column resolves its source. -/
theorem quasiIso_of_eq_columnInclusion {G : D ⥤ Ab.{w}} [G.Additive] {E : B ⥤ Ab.{w}}
    {hE : E.PreservesZeroMorphisms} {t : T ⟶ J ⋙ Φ ⋙ HomologicalComplex.eval _ _ 0}
    {hz : ∀ M, IsZero ((Φ.obj (J.obj M)).X 1)}
    {Ψ : CochainComplex B ℤ ⥤ CochainComplex D ℤ}
    (hΨ : (J ⋙ Φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up ℤ) = Ψ)
    {i : T.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ Ψ} (hi : columnInclusion t hz ≍ i)
    (s : ∀ N, E.obj N ⟶ G.obj (T.obj N))
    (hs : ∀ {N N' : B} (f : N ⟶ N'), E.map f ≫ s N' = s N ≫ G.map (T.map f))
    (M : CochainComplex A ℤ) (a₀ : ℤ) (ha₀ : a₀ ≤ 0)
    (hK : ∀ (M : A) (q : ℤ), (q < a₀ ∨ 0 < q) → IsZero ((Φ.obj (J.obj (I.obj M))).X q))
    (φ : (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((I.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (Ψ.obj ((I.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)))
    (hφ : ∀ a, φ.f a = s (I.obj (M.X a)) ≫
      G.map ((i.app ((I.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).f a))
    (hq : ∀ (M : A) (χ : (HomologicalComplex.single Ab.{w} (ComplexShape.up ℤ) 0).obj
        (E.obj (I.obj M)) ⟶
          (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Φ.obj (J.obj (I.obj M)))),
      χ.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
        s (I.obj M) ≫ G.map (t.app (I.obj M)) → QuasiIso χ) :
    QuasiIso φ := by
  subst hΨ
  obtain rfl := eq_of_heq hi
  refine SatakeTheory.RankOne.quasiIso_of_columnInclusion t hz s (fun {N N'} f => ?_) M a₀ ha₀ hK φ
    hφ hq
  rw [← Category.assoc, hs, Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp]
  exact congrArg (s N ≫ G.map ·) (t.naturality f)

end Column

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y Z S : Over (Spec (CommRingCat.of k))} (p : Y ⟶ X) (ρ : Z ⟶ Y)
  {P₀ : Y.left.Modules} {P : Z.left.Modules} (ι : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P)
  [P₀.IsQuasicoherent] [P.IsQuasicoherent] {q : Z ⟶ S}

namespace ConnectionAlong

open _root_.ClassicalLanglands.ConnectionAlong

variable {U : X.left.Opens} {W : Y.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U) {n : ℕ}
  (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
  (hΦ : ∀ r, Φ.coeff r = mulOn X U r) (F : Fin n → vectorFields X ⊤)
  (hF : ∀ V : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, V) =>
    ∑ j, a j • restrictVectorField (le_top : V ≤ ⊤) (F j))
  (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1)
  (C : ConnectionAlong (ρ ≫ p) q P) [CharZero k] [Smooth X.hom]

/-- The comparison of one term into the top forms, on sections over an open. -/
def pushTopSections (N : DModule X) :
    (affineSections W).obj ((relativeTensorQuasicoherent p P₀).obj
        ((forgetQuasicoherent X).obj N)) ⟶
      (sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).obj
        (((C.deRhamFunctor n).obj N.obj).X 0) :=
  AddCommGrpCat.ofHom ((pushComparison p ρ ι ((forgetAction X).obj N.obj)).app W).hom ≫
    (sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).map ((C.deRhamTopMap F hF).app N)

omit [CharZero k] [Smooth X.hom] in
/-- The comparison on sections over an open is natural. -/
theorem app_pushComparison_naturality {N N' : DModule X} (f : N ⟶ N') :
    (forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P₀ ⋙ affineSections W).map f ≫
        AddCommGrpCat.ofHom ((pushComparison p ρ ι ((forgetAction X).obj N'.obj)).app W).hom =
      AddCommGrpCat.ofHom ((pushComparison p ρ ι ((forgetAction X).obj N.obj)).app W).hom ≫
        (sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).map
          ((restrictedTensor (ρ ≫ p) q P).map f) :=
  congr(Scheme.Modules.Hom.app $(pushComparison_naturality p ρ ι ((forgetAction X).map f.hom)) W)

include h Φ hΦ hv in
/-- One column: the comparison into the top forms of one induced D-module. -/
theorem quasiIso_sections_pushTopSections
    (hι : IsMonomialPresentation p ρ ι h Φ hΦ F hv C)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (hρW : IsAffineOpen (ρ.left ⁻¹ᵁ W))
    (M : (qcProp X.left).FullSubcategory)
    (χ : (HomologicalComplex.single Ab.{u} (ComplexShape.up ℤ) 0).obj
        ((affineSections W).obj ((relativeTensorQuasicoherent p P₀).obj
          ((forgetQuasicoherent X).obj ((induceQuasicoherent X).obj M)))) ⟶
      ((sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((C.deRhamFunctor n).obj ((induceAction X).obj M.obj)))
    (hχ : χ.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
      C.pushTopSections p ρ ι F hF ((induceQuasicoherent X).obj M)) :
    QuasiIso χ := by
  refine quasiIso_sections_of_pushComparison p ρ ι h Φ hΦ F hF hv C M hι hU hW hρW χ fun y => ?_
  let N := (induceAction X).obj M.obj
  let G := sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)
  let e := (C.tensor N).deRhamComplexNat.extendXIso
    (ComplexShape.embeddingUpIntGE (-(n : ℤ))) (i := n) (i' := 0) (by simp)
  let A : Ab.{u} := (affineSections W).obj ((relativeTensorQuasicoherent p P₀).obj
    ((forgetQuasicoherent X).obj ((induceQuasicoherent X).obj M)))
  let s := HomologicalComplex.singleObjXSelf (V := Ab.{u}) (ComplexShape.up ℤ) 0 A
  refine (congrArg (G.map e.hom).hom (ConcreteCategory.congr_hom hχ (s.inv.hom y))).trans ?_
  refine (congrArg (fun z => (G.map e.hom).hom
      ((C.pushTopSections p ρ ι F hF ((induceQuasicoherent X).obj M)).hom z))
    (ConcreteCategory.congr_hom s.inv_hom_id y)).trans ?_
  exact congr(($(Iso.inv_hom_id e)).val.app (op (ρ.left ⁻¹ᵁ W))
    (RelativeForm.ofFrame (p := ρ ≫ p) (V := ρ.left ⁻¹ᵁ W)
      (N := tensorSheaf (ρ ≫ p) P N) F hF
      (fun _ : Set.powersetCard (Fin n) n =>
        ((pushComparison p ρ ι ((forgetAction X).obj N)).app W y :
          Γ(tensorSheaf (ρ ≫ p) P N, ρ.left ⁻¹ᵁ W)))))

include h Φ hΦ hv in
/-- **Untwisting on sections, for a complex of induced D-modules**: the comparison into the top
forms is a quasi-isomorphism. -/
theorem quasiIso_sections_deRhamTopInclusion
    (hι : IsMonomialPresentation p ρ ι h Φ hΦ F hv C)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (hρW : IsAffineOpen (ρ.left ⁻¹ᵁ W))
    (M : CochainComplex (qcProp X.left).FullSubcategory ℤ)
    (φ : ((forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P₀ ⋙
        affineSections W).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ⟶
      ((sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((C.totalDeRham n).obj
          (((induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)))
    (hφ : ∀ a, φ.f a = AddCommGrpCat.ofHom
        ((pushComparison p ρ ι ((forgetAction X).obj ((induceAction X).obj (M.X a).obj))).app W).hom
        ≫
      (sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).map
      (((C.deRhamTopInclusion F hF).app
        (((induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).f a)) :
    QuasiIso φ := by
  refine quasiIso_of_eq_columnInclusion (I := induceQuasicoherent X)
    (G := sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W))
    (E := forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P₀ ⋙ affineSections W)
    (t := C.deRhamTopMap F hF) (hz := fun M => C.isZero_deRhamFunctor_obj_X_one F hF M.obj)
    (Ψ := C.totalDeRham n) rfl (i := C.deRhamTopInclusion F hF) HEq.rfl
    (fun N => AddCommGrpCat.ofHom ((pushComparison p ρ ι ((forgetAction X).obj N.obj)).app W).hom)
    (app_pushComparison_naturality p ρ ι) M (-(n : ℤ)) (by omega) (fun N b hb => ?_) φ hφ
    fun N χ hχ => C.quasiIso_sections_pushTopSections p ρ ι h Φ hΦ F hF hv hι hU hW hρW N χ hχ
  rcases hb with hb | hb
  · exact (C.tensor _).deRhamComplexNat.isZero_extend_X _ b fun i hi => by
      simp only [ComplexShape.embeddingUpIntGE_f] at hi
      omega
  · obtain ⟨i, hi⟩ : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = b :=
      ⟨(b + n).toNat, by simp only [ComplexShape.embeddingUpIntGE_f]; omega⟩
    exact (isZero_formsModule_of_lt F hF (by
        simp only [ComplexShape.embeddingUpIntGE_f] at hi; omega) _).of_iso
      ((C.tensor _).deRhamComplexNat.extendXIso _ hi)

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
