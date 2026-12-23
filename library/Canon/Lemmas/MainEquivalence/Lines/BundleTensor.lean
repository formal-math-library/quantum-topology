import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst
import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos
import Canon.Lemmas.MainEquivalence.Lines.InvertibleLines

/-!
# The line of a tensor product of line bundles

On affine test schemes the sections of a tensor product of line bundles are the tensor product of
the sections.  So the line of a tensor product on a prestack is the tensor product of the lines.

## Main definitions

* `LanglandsStatement.StackLine.ofBundleTensorIso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry
open scoped TensorProduct

namespace LanglandsStatement.StackLine

variable {k : Type u} [Field k] {Z : ClassicalPrestack k} {L M : StackModule (spectra Z)}
  (hL : L.IsLineBundle) (hM : M.IsLineBundle)

/-- The product of sections at a point. -/
def sectionProduct (a : Z.obj) : ((ofBundle hL).tensor (ofBundle hM)).module a →ₗ[Z.p.obj a]
    (ofBundle (hL.tensor hM)).module a :=
  TensorProduct.lift (LinearMap.mk₂ _
    (fun (x : (ofBundle hL).module a) (y : (ofBundle hM).module a) =>
      (show (ofBundle (hL.tensor hM)).module a from
        Scheme.Modules.tmul (M := L.obj (op a)) (N := M.obj (op a)) (U := ⊤) x y))
    (fun x x' y => Scheme.Modules.add_tmul_left (M := L.obj (op a)) (N := M.obj (op a)) (U := ⊤)
      x x' y)
    (fun r x y => Scheme.Modules.smul_tmul_left (M := L.obj (op a)) (N := M.obj (op a)) (U := ⊤)
      (functions a r) x y)
    (fun x y y' => Scheme.Modules.tmul_add_right (M := L.obj (op a)) (N := M.obj (op a)) (U := ⊤)
      x y y')
    (fun r x y => Scheme.Modules.tmul_smul_right (M := L.obj (op a)) (N := M.obj (op a)) (U := ⊤)
      (functions a r) x y))

/-- The products of sections are all the sections of the tensor product. -/
theorem surjective_sectionProduct (a : Z.obj) : Function.Surjective (sectionProduct hL hM a) := by
  have := (hL.isLocallyFree (op a)).isVectorBundle.isQuasicoherent
  have := (hM.isLocallyFree (op a)).isVectorBundle.isQuasicoherent
  have : IsAffine ((spectra Z).obj (op a)).left := inferInstanceAs (IsAffine (Spec _))
  intro z
  obtain ⟨w, rfl⟩ := (Scheme.Modules.bijective_tmulLinear (M := L.obj (op a)) (N := M.obj (op a))
    (isAffineOpen_top _)).2 z
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
  | tmul x y => exact ⟨(show (ofBundle hL).module a from x) ⊗ₜ
      (show (ofBundle hM).module a from y), rfl⟩
  | add w w' hw hw' =>
    obtain ⟨v, hv⟩ := hw
    obtain ⟨v', hv'⟩ := hw'
    exact ⟨v + v', (map_add _ _ _).trans ((congrArg₂ (· + ·) hv hv').trans (map_add _ _ _).symm)⟩

/-- **The line of a tensor product** is the tensor product of the lines. -/
def ofBundleTensorIso : ((ofBundle hL).tensor (ofBundle hM)).Iso (ofBundle (hL.tensor hM)) where
  app a := LinearEquiv.ofBijective (sectionProduct hL hM a)
    (Module.Invertible.bijective_of_surjective (surjective_sectionProduct hL hM a))
  naturality {a b} φ x := by
    induction x using TensorProduct.induction_on with
    | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
    | tmul x y => exact (Scheme.Modules.tensorPullback_tensorMap_pullbackSec
        ((spectra Z).map φ.op).left (L.map φ.op) (M.map φ.op) (U := ⊤) x y).symm
    | add x y hx hy => exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans
          ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).symm))

end LanglandsStatement.StackLine

end
