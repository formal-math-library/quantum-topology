import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InducedDeRham
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.Untwist
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Untwisting resolves the de Rham complex on sections

The map `p'^* N ⊗ P₀ ⟶ ρ_*(p^* N ⊗ P)` is natural in `N`. For an induced D-module, over an
affine open `W` with a monomial presentation, a map from the sections of `p'^*(D ⊗ M) ⊗ P₀` to
the sections over `ρ⁻¹W` of `DR(p^*(D ⊗ M) ⊗ P)` that is this map into the top degree is a
quasi-isomorphism.

## Main results

* `ClassicalLanglands.pushComparison_naturality`
* `ClassicalLanglands.ConnectionAlong.quasiIso_sections_of_pushComparison`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z S : Over (Spec (CommRingCat.of k))} (p : Y ⟶ X) (ρ : Z ⟶ Y)
  {P₀ : Y.left.Modules} {P : Z.left.Modules} (ι : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P)

attribute [local instance] sectionsAlgebra

/-- The comparison is natural in the module on `X`. -/
theorem pushComparison_naturality {N N' : X.left.Modules} (f : N ⟶ N') :
    (moduleBimodule p P₀).sheafTensor.map f.val ≫ pushComparison p ρ ι N' =
      pushComparison p ρ ι N ≫ (Scheme.Modules.pushforward ρ.left).map
        ((moduleBimodule (ρ ≫ p) P).sheafTensor.map f.val) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.left.ringCatSheaf.obj)
  change (PresheafOfModules.sheafification (𝟙 Y.left.ringCatSheaf.obj)).map
      ((moduleBimodule p P₀).tensorMap f.val) ≫ _ = _
  rw [pushComparison, pushComparison, ← adj.homEquiv_naturality_left_symm]
  refine Eq.trans (congrArg _ ?_) (adj.homEquiv_naturality_right_symm _ _)
  refine PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  let a : (moduleBimodule p P₀).TensorObj N.val W.unop →+
      Γ(relativeTensor (ρ ≫ p) N' P, ρ.left ⁻¹ᵁ W.unop) :=
    (pushComparisonApp p ρ ι N' W.unop).toAddMonoidHom.comp
      ((moduleBimodule p P₀).tensorMapApp f.val W.unop).toAddMonoidHom
  let g : relativeTensor (ρ ≫ p) N P ⟶ relativeTensor (ρ ≫ p) N' P :=
    (moduleBimodule (ρ ≫ p) P).sheafTensor.map f.val
  let b : (moduleBimodule p P₀).TensorObj N.val W.unop →+
      Γ(relativeTensor (ρ ≫ p) N' P, ρ.left ⁻¹ᵁ W.unop) :=
    (g.app (ρ.left ⁻¹ᵁ W.unop)).hom.comp
      (pushComparisonApp p ρ ι N W.unop).toAddMonoidHom
  refine DFunLike.congr_fun (show a = b from
    (moduleBimodule p P₀).tensor_ext (M := N.val) fun V t m => ?_) z
  refine (congrArg (pushComparisonApp p ρ ι N' W.unop)
    ((moduleBimodule p P₀).tensorMapApp_tmul (M := N.val) f.val V t m)).trans ?_
  refine (pushComparisonApp_tmul p ρ ι N' W.unop V t _).trans ?_
  refine Eq.trans ?_ (congrArg (g.app (ρ.left ⁻¹ᵁ W.unop)).hom
    (pushComparisonApp_tmul p ρ ι N W.unop V t m)).symm
  refine Eq.trans ?_ (Scheme.Modules.map_sheafificationSection
    ((moduleBimodule (ρ ≫ p) P).tensorMap f.val) (ρ.left ⁻¹ᵁ W.unop) _).symm
  exact congrArg (Scheme.Modules.sheafificationSection _ _)
    ((moduleBimodule (ρ ≫ p) P).tensorMapApp_tmul (M := N.val) f.val
      ⟨V.1, preimage_le_comp_preimage p ρ V.2⟩ _ m).symm

namespace ConnectionAlong

open _root_.ClassicalLanglands.ConnectionAlong

variable {U : X.left.Opens} {W : Y.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U) {n : ℕ}
  (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
  (hΦ : ∀ r, Φ.coeff r = mulOn X U r) (F : Fin n → vectorFields X ⊤)
  (hF : ∀ V : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, V) =>
    ∑ j, a j • restrictVectorField (le_top : V ≤ ⊤) (F j))
  (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1) {q : Z ⟶ S}
  (C : ConnectionAlong (ρ ≫ p) q P) (M : (Scheme.Modules.qcProp X.left).FullSubcategory)
  [CharZero k] [Smooth X.hom] [P₀.IsQuasicoherent] [P.IsQuasicoherent]

include h Φ hΦ hv hF in
/-- **Untwisting on sections**: a map to the sections of the de Rham complex that is the
comparison into the top degree is a quasi-isomorphism. -/
theorem quasiIso_sections_of_pushComparison (hι : IsMonomialPresentation p ρ ι h Φ hΦ F hv C)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (hρW : IsAffineOpen (ρ.left ⁻¹ᵁ W))
    (φ : (HomologicalComplex.single Ab.{u} (ComplexShape.up ℤ) 0).obj
        (AddCommGrpCat.of Γ(tensorSheaf p P₀ ((induceAction X).obj M.obj), W)) ⟶
      ((sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((C.deRhamFunctor n).obj ((induceAction X).obj M.obj)))
    (hφ : ∀ y, ((sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).map
        ((C.tensor ((induceAction X).obj M.obj)).deRhamComplexNat.extendXIso
          (ComplexShape.embeddingUpIntGE (-(n : ℤ))) (i := n) (i' := 0) (by simp)).hom).hom
        ((φ.f 0).hom ((HomologicalComplex.singleObjXSelf (V := Ab.{u}) (ComplexShape.up ℤ) 0
          (AddCommGrpCat.of Γ(tensorSheaf p P₀ ((induceAction X).obj M.obj), W))).inv.hom y)) =
      RelativeForm.ofFrame (p := ρ ≫ p) (V := ρ.left ⁻¹ᵁ W)
        (N := tensorSheaf (ρ ≫ p) P ((induceAction X).obj M.obj)) F hF
        (fun _ : Set.powersetCard (Fin n) n =>
          ((pushComparison p ρ ι ((forgetAction X).obj ((induceAction X).obj M.obj))).app W y :
            Γ(tensorSheaf (ρ ≫ p) P ((induceAction X).obj M.obj), ρ.left ⁻¹ᵁ W)))) :
    QuasiIso φ := by
  refine CochainComplex.quasiIso_single_map_extend
    (sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W))
    (C.tensor ((induceAction X).obj M.obj)).deRhamComplexNat
    (fun i hi => isZero_formsModule_of_lt F hF hi _) φ _ hφ
    (fun i hi η hη => C.exists_formsD_eq F hF (preimage_le_comp_preimage p ρ h) Φ hΦ hv M.obj hU
      hρW hi η hη)
    (fun y θ hθ => eq_zero_of_pushComparison_eq_formsD p ρ ι h Φ hΦ M.obj F hF hv C hι hU hW hρW
      y θ hθ.symm)
    fun (η : RelativeForm (ρ ≫ p) (tensorSheaf (ρ ≫ p) P ((induceAction X).obj M.obj)) n
      (ρ.left ⁻¹ᵁ W)) => ?_
  obtain ⟨ζ, θ₁, hζ⟩ := C.exists_inducedUnit_add_formsD F hF (preimage_le_comp_preimage p ρ h) Φ
    hΦ hv M.obj hU hρW η
  obtain ⟨y, θ₂, hy⟩ := exists_pushComparison_eq_inducedUnit_add_formsD p ρ ι h Φ hΦ M.obj F hF
    hv C hι hU hρW ζ
  refine ⟨y, θ₂ - θ₁, hy.trans ?_⟩
  change _ = η + (C.tensor ((induceAction X).obj M.obj)).formsD ((ComplexShape.up ℕ).prev n) n
    (ρ.left ⁻¹ᵁ W) (θ₂ - θ₁)
  rw [map_sub, hζ]
  abel

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
